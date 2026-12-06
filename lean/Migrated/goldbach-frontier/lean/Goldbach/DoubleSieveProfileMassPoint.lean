import Goldbach.DoubleSieveProfileLambda
import Goldbach.DoubleSieveProfileOrbit

/-! # Double sieve · A1: the window of `dsCont` over `(A, B]` against cell ranges

On the box, for `u ∈ [A/T, B/T]`: `G t u ≤ T · Q t` with
`Q = mainF + thinOut + thinIn` (`G_le_Q`): the overshoot part through the cell tuple of
`(t, u)` and three ranges of `T` (`B/B₅ < T ≤ A/A₅`, `A/B₅ < T ≤ B/B₅`, `A/A₅ < T ≤ B/A₅`), the thin
bits of `t₁..t₄`, and the thin bit of `u` through the range `A/p < T ≤ 4B/p`, `p` the upper end of
the cell of `u`. Hence `inner B - inner A ≤ (B - A) · Q` (`window_le_Q`). -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace DsA1

/-- Ordered four-tuples of cells. -/
def S4 : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => Finset.Icc 40 300

lemma mem_S4 {c : Fin 4 → ℕ} : c ∈ S4 ↔ ∀ i, c i ∈ Finset.Icc 40 300 := by
  unfold S4; exact Fintype.mem_piFinset

attribute [irreducible] S4

def kap (X : ℕ) : ℝ := 128 / Real.log (zR X) ^ 5

def Kc (τ : DSTable) (X : ℕ) (c : Fin 5 → ℕ) : ℝ :=
  (dsRNum τ (List.ofFn c) : ℝ) / 10000 * ∏ i, (300 / (Real.log (x X) * c i))

def mainF (τ : DSTable) (X : ℕ) (A B t₁ t₂ t₃ t₄ : ℝ) : ℝ :=
  ∑ c ∈ S5, Kc τ X c *
    (lamF X (c 0) (c 1) (c 2) (c 3) (B / cB X (c 4)) (A / cA X (c 4)) t₁ t₂ t₃ t₄ +
     lamF X (c 0) (c 1) (c 2) (c 3) (A / cB X (c 4)) (B / cB X (c 4)) t₁ t₂ t₃ t₄ +
     lamF X (c 0) (c 1) (c 2) (c 3) (A / cA X (c 4)) (B / cA X (c 4)) t₁ t₂ t₃ t₄)

def thinOut (X : ℕ) (t₁ t₂ t₃ t₄ : ℝ) : ℝ :=
  kap X * (th X t₁ / (t₁ * t₂ * t₃ * t₄) + th X t₂ / (t₁ * t₂ * t₃ * t₄) +
    th X t₃ / (t₁ * t₂ * t₃ * t₄) + th X t₄ / (t₁ * t₂ * t₃ * t₄))

def thinIn (X : ℕ) (A B t₁ t₂ t₃ t₄ : ℝ) : ℝ :=
  kap X * ∑ c' ∈ Icc 40 300, ∑ d ∈ S4,
    lamF X (d 0) (d 1) (d 2) (d 3) (A / cB X c') (4 * B / cB X c') t₁ t₂ t₃ t₄

lemma kap_nonneg (X : ℕ) (hZ : 2 ≤ zR X) : 0 ≤ kap X := by
  unfold kap; have := logZ_pos hZ; positivity

lemma Kc_nonneg (τ : DSTable) (X : ℕ) (hx : 1 < x X) (c : Fin 5 → ℕ) : 0 ≤ Kc τ X c := by
  unfold Kc
  have h1 : (0 : ℝ) ≤ dsRNum τ (List.ofFn c) := by exact_mod_cast DsM1.dsRNum_nonneg τ _
  have hl := Real.log_pos hx
  refine mul_nonneg (div_nonneg h1 (by norm_num)) (prod_nonneg fun i _ => ?_)
  have : (0 : ℝ) ≤ c i := Nat.cast_nonneg _
  positivity

lemma lamF_nonneg (X : ℕ) (c₁ c₂ c₃ c₄ : ℕ) (α β : ℝ) {t₁ t₂ t₃ t₄ : ℝ}
    (hT : 0 < t₁ * t₂ * t₃ * t₄) : 0 ≤ lamF X c₁ c₂ c₃ c₄ α β t₁ t₂ t₃ t₄ := by
  unfold lamF
  have := ci_nonneg X c₁ t₁; have := ci_nonneg X c₂ t₂
  have := ci_nonneg X c₃ t₃; have := ci_nonneg X c₄ t₄
  have : (0 : ℝ) ≤ if α < t₁ * t₂ * t₃ * t₄ ∧ t₁ * t₂ * t₃ * t₄ ≤ β then 1 else 0 := by
    split_ifs <;> norm_num
  positivity

lemma lamF_at_cells (X : ℕ) (α β : ℝ) {t₁ t₂ t₃ t₄ T : ℝ} (hTd : T = t₁ * t₂ * t₃ * t₄)
    (hT : 0 < T) :
    T * lamF X (dsCellX X t₁) (dsCellX X t₂) (dsCellX X t₃) (dsCellX X t₄)
      α β t₁ t₂ t₃ t₄ = if α < T ∧ T ≤ β then 1 else 0 := by
  unfold lamF ci
  simp only [if_true, one_mul]
  rw [← hTd, mul_comm, div_mul_cancel₀ _ hT.ne']

lemma cell_ge {X : ℕ} (hx : 1 < x X) (hlog : 2 / 15 * Real.log (x X) ≤ Real.log (zR X))
    (hZ : 2 ≤ zR X) {t : ℝ} (ht : zR X ≤ t) : 40 ≤ dsCellX X t := by
  have hl := Real.log_pos hx
  unfold dsCellX
  apply Nat.le_floor
  have h := Real.log_le_log (by linarith) ht
  rw [le_div_iff₀ hl]
  push_cast
  linarith

lemma cell_mem_Icc {X : ℕ} (hx : 1 < x X) (hlog : 2 / 15 * Real.log (x X) ≤ Real.log (zR X))
    (hZ : 2 ≤ zR X) {t : ℝ} (ht : zR X ≤ t) (htx : t ≤ x X) : dsCellX X t ∈ Finset.Icc 40 300 :=
  mem_Icc.mpr ⟨cell_ge hx hlog hZ ht, cellX_le hx (by linarith) htx⟩

lemma log_ge_cell {X : ℕ} (hx : 1 < x X) {t : ℝ} (ht : 1 ≤ t) :
    Real.log (x X) * dsCellX X t / 300 ≤ Real.log t := by
  have h := (cell_mem hx ht rfl).1
  unfold cA at h
  have := Real.log_le_log (Real.exp_pos _) h
  rwa [Real.log_exp] at this

lemma inv_log_le {X : ℕ} (hx : 1 < x X) (hlog : 2 / 15 * Real.log (x X) ≤ Real.log (zR X))
    (hZ : 2 ≤ zR X) {t : ℝ} (ht : zR X ≤ t) :
    1 / Real.log t ≤ 300 / (Real.log (x X) * dsCellX X t) := by
  have hl := Real.log_pos hx
  have hc : (40 : ℝ) ≤ dsCellX X t := by exact_mod_cast cell_ge hx hlog hZ ht
  have h := log_ge_cell hx (show 1 ≤ t by linarith)
  have hpos : 0 < Real.log (x X) * dsCellX X t / 300 := by positivity
  calc 1 / Real.log t ≤ 1 / (Real.log (x X) * dsCellX X t / 300) :=
        one_div_le_one_div_of_le hpos h
    _ = _ := by field_simp

lemma mul5_le {a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃)
    (h₄ : a₄ ≤ b₄) (h₅ : a₅ ≤ b₅) (p₁ : 0 ≤ a₁) (p₂ : 0 ≤ a₂) (p₃ : 0 ≤ a₃) (p₄ : 0 ≤ a₄)
    (p₅ : 0 ≤ a₅) : a₁ * a₂ * a₃ * a₄ * a₅ ≤ b₁ * b₂ * b₃ * b₄ * b₅ := by
  have q₁ := p₁.trans h₁; have q₂ := p₂.trans h₂; have q₃ := p₃.trans h₃
  have q₄ := p₄.trans h₄
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h₁ h₂ p₂ q₁) h₃ p₃ (mul_nonneg q₁ q₂))
    h₄ p₄ (by positivity)) h₅ p₅ (by positivity)

lemma cB_eq_rpow (X c : ℕ) (hx : 0 < x X) :
    cB X c = x X ^ (((c : ℝ) + 1) / 300) := by
  unfold cB; rw [Real.rpow_def_of_pos hx]; ring_nf

/-- The pointwise bound. -/
lemma G_le_Q {τ : DSTable} (hτ : dsTableOK τ) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR X)
    (hZx : zR X ≤ x X) (hlog : 2 / 15 * Real.log (x X) ≤ Real.log (zR X)) {A B : ℝ} (hA : 0 < A)
    (hAB : A ≤ B) {t₁ t₂ t₃ t₄ : ℝ} (h₁ : t₁ ∈ Icc (zR X) (x X)) (h₂ : t₂ ∈ Icc (zR X) (x X))
    (h₃ : t₃ ∈ Icc (zR X) (x X)) (h₄ : t₄ ∈ Icc (zR X) (x X)) {u : ℝ}
    (hu1 : A / (t₁ * t₂ * t₃ * t₄) ≤ u) (hu2 : u ≤ B / (t₁ * t₂ * t₃ * t₄)) :
    G τ X t₁ t₂ t₃ t₄ u ≤ (t₁ * t₂ * t₃ * t₄) *
      (mainF τ X A B t₁ t₂ t₃ t₄ + thinOut X t₁ t₂ t₃ t₄ + thinIn X A B t₁ t₂ t₃ t₄) := by
  set T := t₁ * t₂ * t₃ * t₄ with hTdef
  have hT : 0 < T := T_pos hZ h₁.1 h₂.1 h₃.1 h₄.1
  have hk := kap_nonneg X hZ
  have hm0 : 0 ≤ mainF τ X A B t₁ t₂ t₃ t₄ := sum_nonneg fun c _ =>
    mul_nonneg (Kc_nonneg τ X hx c) (add_nonneg (add_nonneg (lamF_nonneg X _ _ _ _ _ _ hT)
      (lamF_nonneg X _ _ _ _ _ _ hT)) (lamF_nonneg X _ _ _ _ _ _ hT))
  have ho0 : 0 ≤ thinOut X t₁ t₂ t₃ t₄ := by
    unfold thinOut
    have := th_nonneg X t₁; have := th_nonneg X t₂; have := th_nonneg X t₃
    have := th_nonneg X t₄
    positivity
  have hi0 : 0 ≤ thinIn X A B t₁ t₂ t₃ t₄ :=
    mul_nonneg hk (sum_nonneg fun _ _ => sum_nonneg fun _ _ => lamF_nonneg X _ _ _ _ _ _ hT)
  by_cases hu : u ∈ Ioc (zR X) (x X)
  swap
  · unfold G; rw [indicator_of_notMem hu]; positivity
  have hu0 : 0 < u := by linarith [hu.1]
  -- logarithms
  have l1 := log_ge hZ h₁.1; have l2 := log_ge hZ h₂.1; have l3 := log_ge hZ h₃.1
  have l4 := log_ge hZ h₄.1; have l5 := log_ge hZ hu.1.le
  have lz := logZ_pos hZ
  set D := Real.log t₁ * Real.log t₂ * Real.log t₃ * Real.log t₄ * Real.log u with hD
  have hDge : Real.log (zR X) ^ 5 ≤ D := by
    rw [hD]
    calc Real.log (zR X) ^ 5 = Real.log (zR X) * Real.log (zR X) * Real.log (zR X) *
          Real.log (zR X) * Real.log (zR X) := by ring
      _ ≤ _ := by
          have := lz.le.trans l1; have := lz.le.trans l2; have := lz.le.trans l3
          have := lz.le.trans l4
          gcongr
  have hDpos : 0 < D := (pow_pos lz 5).trans_le hDge
  have hG : G τ X t₁ t₂ t₃ t₄ u = Phi τ (dsCellX X t₁, dsCellX X t₂, dsCellX X t₃, dsCellX X t₄,
      dsCellX X u) / D + 128 * (th X t₁ + th X t₂ + th X t₃ + th X t₄) / D +
      128 * th X u / D := by
    unfold G; rw [indicator_of_mem hu, dsPsi_five]; ring
  -- (a) the overshoot part
  have ha : Phi τ (dsCellX X t₁, dsCellX X t₂, dsCellX X t₃, dsCellX X t₄, dsCellX X u) / D ≤
      T * mainF τ X A B t₁ t₂ t₃ t₄ := by
    set cs : Fin 5 → ℕ := ![dsCellX X t₁, dsCellX X t₂, dsCellX X t₃, dsCellX X t₄, dsCellX X u]
    have hcs : cs ∈ S5 := mem_S5.mpr fun i => by
      fin_cases i
      · exact cell_mem_Icc hx hlog hZ h₁.1 h₁.2
      · exact cell_mem_Icc hx hlog hZ h₂.1 h₂.2
      · exact cell_mem_Icc hx hlog hZ h₃.1 h₃.2
      · exact cell_mem_Icc hx hlog hZ h₄.1 h₄.2
      · exact cell_mem_Icc hx hlog hZ hu.1.le hu.2
    have hPhi : Phi τ (dsCellX X t₁, dsCellX X t₂, dsCellX X t₃, dsCellX X t₄, dsCellX X u) =
        (dsRNum τ (List.ofFn cs) : ℝ) / 10000 := by
      unfold Phi; simp [cs, List.ofFn_succ]
    have hPhi0 : (0 : ℝ) ≤ (dsRNum τ (List.ofFn cs) : ℝ) / 10000 := by
      have : (0 : ℝ) ≤ dsRNum τ (List.ofFn cs) := by exact_mod_cast DsM1.dsRNum_nonneg τ _
      positivity
    have hinvD : 1 / D ≤ ∏ i, (300 / (Real.log (x X) * cs i)) := by
      rw [Fin.prod_univ_five]
      simp only [cs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons]
      have e1 := inv_log_le hx hlog hZ h₁.1; have e2 := inv_log_le hx hlog hZ h₂.1
      have e3 := inv_log_le hx hlog hZ h₃.1; have e4 := inv_log_le hx hlog hZ h₄.1
      have e5 := inv_log_le hx hlog hZ hu.1.le
      have p1 : 0 < Real.log t₁ := lz.trans_le l1
      have p2 : 0 < Real.log t₂ := lz.trans_le l2
      have p3 : 0 < Real.log t₃ := lz.trans_le l3
      have p4 : 0 < Real.log t₄ := lz.trans_le l4
      have p5 : 0 < Real.log u := lz.trans_le l5
      calc 1 / D = (1 / Real.log t₁) * (1 / Real.log t₂) * (1 / Real.log t₃) *
            (1 / Real.log t₄) * (1 / Real.log u) := by rw [hD]; field_simp
        _ ≤ _ := mul5_le e1 e2 e3 e4 e5 (by positivity) (by positivity) (by positivity)
            (by positivity) (by positivity)
    have hKc : Phi τ (dsCellX X t₁, dsCellX X t₂, dsCellX X t₃, dsCellX X t₄, dsCellX X u) / D ≤
        Kc τ X cs := by
      rw [hPhi, div_eq_mul_one_div _ D]
      unfold Kc
      exact mul_le_mul_of_nonneg_left hinvD hPhi0
    -- the three ranges cover the window
    have huA : cA X (cs 4) ≤ u ∧ u < cB X (cs 4) := cell_mem hx (by linarith [hu.1]) rfl
    have hcA := cA_pos X (cs 4)
    have hT1 : A / cB X (cs 4) < T := by
      have : A / u ≤ T := by rw [div_le_iff₀ hu0]; rw [div_le_iff₀ hT] at hu1; linarith
      exact lt_of_lt_of_le (div_lt_div_of_pos_left hA hu0 huA.2) this
    have hT2 : T ≤ B / cA X (cs 4) := by
      have : T ≤ B / u := by rw [le_div_iff₀ hu0]; rw [le_div_iff₀ hT] at hu2; linarith
      exact this.trans (div_le_div_of_nonneg_left (by linarith) hcA huA.1)
    have hcover : 1 ≤ (if B / cB X (cs 4) < T ∧ T ≤ A / cA X (cs 4) then (1 : ℝ) else 0) +
        (if A / cB X (cs 4) < T ∧ T ≤ B / cB X (cs 4) then (1 : ℝ) else 0) +
        (if A / cA X (cs 4) < T ∧ T ≤ B / cA X (cs 4) then (1 : ℝ) else 0) := by
      have n1 : (0 : ℝ) ≤ if B / cB X (cs 4) < T ∧ T ≤ A / cA X (cs 4) then 1 else 0 := by
        split_ifs <;> norm_num
      have n2 : (0 : ℝ) ≤ if A / cB X (cs 4) < T ∧ T ≤ B / cB X (cs 4) then 1 else 0 := by
        split_ifs <;> norm_num
      have n3 : (0 : ℝ) ≤ if A / cA X (cs 4) < T ∧ T ≤ B / cA X (cs 4) then 1 else 0 := by
        split_ifs <;> norm_num
      by_cases e1 : T ≤ B / cB X (cs 4)
      · have : (if A / cB X (cs 4) < T ∧ T ≤ B / cB X (cs 4) then (1 : ℝ) else 0) = 1 :=
          if_pos ⟨hT1, e1⟩
        linarith
      · by_cases e2 : T ≤ A / cA X (cs 4)
        · have : (if B / cB X (cs 4) < T ∧ T ≤ A / cA X (cs 4) then (1 : ℝ) else 0) = 1 :=
            if_pos ⟨not_le.mp e1, e2⟩
          linarith
        · have : (if A / cA X (cs 4) < T ∧ T ≤ B / cA X (cs 4) then (1 : ℝ) else 0) = 1 :=
            if_pos ⟨not_le.mp e2, hT2⟩
          linarith
    have hterm : Kc τ X cs ≤ T * (Kc τ X cs *
        (lamF X (cs 0) (cs 1) (cs 2) (cs 3) (B / cB X (cs 4)) (A / cA X (cs 4)) t₁ t₂ t₃ t₄ +
         lamF X (cs 0) (cs 1) (cs 2) (cs 3) (A / cB X (cs 4)) (B / cB X (cs 4)) t₁ t₂ t₃ t₄ +
         lamF X (cs 0) (cs 1) (cs 2) (cs 3) (A / cA X (cs 4)) (B / cA X (cs 4)) t₁ t₂ t₃ t₄)) := by
      have hc0 : cs 0 = dsCellX X t₁ := rfl
      have hc1 : cs 1 = dsCellX X t₂ := rfl
      have hc2 : cs 2 = dsCellX X t₃ := rfl
      have hc3 : cs 3 = dsCellX X t₄ := rfl
      have key : ∀ (K l₁ l₂ l₃ : ℝ), T * (K * (l₁ + l₂ + l₃)) = K * (T * l₁ + T * l₂ + T * l₃) :=
        fun K l₁ l₂ l₃ => by ring
      rw [key, hc0, hc1, hc2, hc3, lamF_at_cells X _ _ hTdef hT,
        lamF_at_cells X _ _ hTdef hT, lamF_at_cells X _ _ hTdef hT]
      have := Kc_nonneg τ X hx cs
      nlinarith
    refine hKc.trans (hterm.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ hT.le
    exact single_le_sum (f := fun c => Kc τ X c *
      (lamF X (c 0) (c 1) (c 2) (c 3) (B / cB X (c 4)) (A / cA X (c 4)) t₁ t₂ t₃ t₄ +
       lamF X (c 0) (c 1) (c 2) (c 3) (A / cB X (c 4)) (B / cB X (c 4)) t₁ t₂ t₃ t₄ +
       lamF X (c 0) (c 1) (c 2) (c 3) (A / cA X (c 4)) (B / cA X (c 4)) t₁ t₂ t₃ t₄))
      (fun c _ => mul_nonneg (Kc_nonneg τ X hx c) (add_nonneg (add_nonneg
        (lamF_nonneg X _ _ _ _ _ _ hT) (lamF_nonneg X _ _ _ _ _ _ hT))
        (lamF_nonneg X _ _ _ _ _ _ hT))) hcs
  -- (b) thin bits of the outer factors
  have hb : 128 * (th X t₁ + th X t₂ + th X t₃ + th X t₄) / D ≤ T * thinOut X t₁ t₂ t₃ t₄ := by
    have e : T * thinOut X t₁ t₂ t₃ t₄ = kap X * (th X t₁ + th X t₂ + th X t₃ + th X t₄) := by
      have hT' : t₁ * t₂ * t₃ * t₄ ≠ 0 := by rw [← hTdef]; exact hT.ne'
      unfold thinOut; rw [hTdef]
      have e : t₁ * t₂ * t₃ * t₄ * (kap X * (th X t₁ / (t₁ * t₂ * t₃ * t₄) +
          th X t₂ / (t₁ * t₂ * t₃ * t₄) + th X t₃ / (t₁ * t₂ * t₃ * t₄) +
          th X t₄ / (t₁ * t₂ * t₃ * t₄))) = kap X * (th X t₁ + th X t₂ + th X t₃ + th X t₄) *
          ((t₁ * t₂ * t₃ * t₄) / (t₁ * t₂ * t₃ * t₄)) := by ring
      rw [e, div_self hT', mul_one]
    rw [e, kap, div_mul_eq_mul_div, div_eq_mul_inv, div_eq_mul_inv]
    have := th_nonneg X t₁; have := th_nonneg X t₂; have := th_nonneg X t₃
    have := th_nonneg X t₄
    have hinv : D⁻¹ ≤ (Real.log (zR X) ^ 5)⁻¹ := inv_anti₀ (pow_pos lz 5) hDge
    have : 0 ≤ 128 * (th X t₁ + th X t₂ + th X t₃ + th X t₄) := by positivity
    calc 128 * (th X t₁ + th X t₂ + th X t₃ + th X t₄) * D⁻¹ ≤
        128 * (th X t₁ + th X t₂ + th X t₃ + th X t₄) * (Real.log (zR X) ^ 5)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv this
      _ = _ := by ring
  -- (c) thin bit of the last factor
  have hc : 128 * th X u / D ≤ T * thinIn X A B t₁ t₂ t₃ t₄ := by
    by_cases hth : dsThin X u
    swap
    · have : th X u = 0 := by unfold th; rw [if_neg hth]
      rw [this, mul_zero, zero_div]
      exact mul_nonneg hT.le hi0
    have hth1 : th X u = 1 := by unfold th; rw [if_pos hth]
    set c' := dsCellX X u
    have hc' : c' ∈ Finset.Icc 40 300 := cell_mem_Icc hx hlog hZ hu.1.le hu.2
    set ds : Fin 4 → ℕ := ![dsCellX X t₁, dsCellX X t₂, dsCellX X t₃, dsCellX X t₄]
    have hds : ds ∈ S4 := mem_S4.mpr fun i => by
      fin_cases i
      · exact cell_mem_Icc hx hlog hZ h₁.1 h₁.2
      · exact cell_mem_Icc hx hlog hZ h₂.1 h₂.2
      · exact cell_mem_Icc hx hlog hZ h₃.1 h₃.2
      · exact cell_mem_Icc hx hlog hZ h₄.1 h₄.2
    have huB : u < cB X c' := (cell_mem hx (by linarith [hu.1]) rfl).2
    have hpB : cB X c' ≤ 4 * u := by
      have := hth
      unfold dsThin at this
      rw [cB_eq_rpow X c' (by linarith)]
      exact this
    have hcB : 0 < cB X c' := Real.exp_pos _
    have hrange : A / cB X c' < T ∧ T ≤ 4 * B / cB X c' := by
      constructor
      · have : A / u ≤ T := by rw [div_le_iff₀ hu0]; rw [div_le_iff₀ hT] at hu1; linarith
        exact lt_of_lt_of_le (div_lt_div_of_pos_left hA hu0 huB) this
      · have : T ≤ B / u := by rw [le_div_iff₀ hu0]; rw [le_div_iff₀ hT] at hu2; linarith
        refine this.trans ?_
        rw [div_le_div_iff₀ hu0 hcB]
        nlinarith
    have hlam : T * lamF X (ds 0) (ds 1) (ds 2) (ds 3) (A / cB X c') (4 * B / cB X c')
        t₁ t₂ t₃ t₄ = 1 := by
      have hd0 : ds 0 = dsCellX X t₁ := rfl
      have hd1 : ds 1 = dsCellX X t₂ := rfl
      have hd2 : ds 2 = dsCellX X t₃ := rfl
      have hd3 : ds 3 = dsCellX X t₄ := rfl
      rw [hd0, hd1, hd2, hd3, lamF_at_cells X _ _ hTdef hT, if_pos hrange]
    have hsum1 : lamF X (ds 0) (ds 1) (ds 2) (ds 3) (A / cB X c') (4 * B / cB X c') t₁ t₂ t₃ t₄ ≤
        ∑ d ∈ S4, lamF X (d 0) (d 1) (d 2) (d 3) (A / cB X c') (4 * B / cB X c') t₁ t₂ t₃ t₄ :=
      single_le_sum (f := fun d => lamF X (d 0) (d 1) (d 2) (d 3) (A / cB X c')
        (4 * B / cB X c') t₁ t₂ t₃ t₄) (fun d _ => lamF_nonneg X _ _ _ _ _ _ hT) hds
    have hsum2 : ∑ d ∈ S4, lamF X (d 0) (d 1) (d 2) (d 3) (A / cB X c') (4 * B / cB X c')
        t₁ t₂ t₃ t₄ ≤ ∑ c'' ∈ Icc 40 300, ∑ d ∈ S4, lamF X (d 0) (d 1) (d 2) (d 3)
          (A / cB X c'') (4 * B / cB X c'') t₁ t₂ t₃ t₄ :=
      single_le_sum (f := fun c'' => ∑ d ∈ S4, lamF X (d 0) (d 1) (d 2) (d 3)
          (A / cB X c'') (4 * B / cB X c'') t₁ t₂ t₃ t₄)
        (fun _ _ => sum_nonneg fun _ _ => lamF_nonneg X _ _ _ _ _ _ hT) hc'
    have hge : kap X ≤ T * thinIn X A B t₁ t₂ t₃ t₄ := by
      unfold thinIn
      calc kap X = kap X * (T * lamF X (ds 0) (ds 1) (ds 2) (ds 3) (A / cB X c')
            (4 * B / cB X c') t₁ t₂ t₃ t₄) := by rw [hlam, mul_one]
        _ ≤ kap X * (T * ∑ c'' ∈ Icc 40 300, ∑ d ∈ S4, lamF X (d 0) (d 1) (d 2) (d 3)
            (A / cB X c'') (4 * B / cB X c'') t₁ t₂ t₃ t₄) := by
          gcongr
          exact hsum1.trans hsum2
        _ = _ := by ring
    refine le_trans ?_ hge
    rw [hth1, mul_one]
    unfold kap
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos lz 5) hDge
  rw [hG]
  have e : T * (mainF τ X A B t₁ t₂ t₃ t₄ + thinOut X t₁ t₂ t₃ t₄ + thinIn X A B t₁ t₂ t₃ t₄) =
      T * mainF τ X A B t₁ t₂ t₃ t₄ + T * thinOut X t₁ t₂ t₃ t₄ + T * thinIn X A B t₁ t₂ t₃ t₄ := by
    ring
  rw [e]
  linarith [ha, hb, hc]

end DsA1

end

end Goldbach
