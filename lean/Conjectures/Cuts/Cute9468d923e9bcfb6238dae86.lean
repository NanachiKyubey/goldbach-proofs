import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring.RingNF

theorem Conjectures.Cuts.Cute9468d923e9bcfb6238dae86
    (stress :
      let V := Fin 17
      let D := ℝ × ℝ
      let E := {ij : V × V // ij.1 < ij.2}
      let dot (u v : D) := u.1 * v.1 + u.2 * v.2
      let div (w v : E → ℝ) (i : V) :=
        (∑ e : E, if e.val.1 = i then w e * v e else 0) -
          ∑ e : E, if e.val.2 = i then w e * v e else 0
      let realizable (v : E → D) := ∃ c : V → D, ∀ e : E, 0 < dot (v e) (c e.val.2 - c e.val.1)
      ∀ v : E → D, ¬realizable v → ∃ w : E → ℝ, 0 ≤ w ∧ (∑ e, w e) = 1 ∧
        ∀ i, div w (fun e => (v e).1) i = 0 ∧ div w (fun e => (v e).2) i = 0)
    (orderedTypes :
      let V := Fin 17
      let D := ℝ × ℝ
      let E := {ij : V × V // ij.1 < ij.2}
      let dot (u v : D) := u.1 * v.1 + u.2 * v.2
      let legal (u n : D) := n = u ∨ n = -u ∨ n = (-u.2,u.1) ∨ n = (u.2,-u.1)
      let h (u n : D) := |dot u n| + |dot (-u.2,u.1) n|
      let div (w v : E → ℝ) (i : V) :=
        (∑ e : E, if e.val.1 = i then w e * v e else 0) -
          ∑ e : E, if e.val.2 = i then w e * v e else 0
      let realizable (v : E → D) := ∃ c : V → D, ∀ e : E, 0 < dot (v e) (c e.val.2 - c e.val.1)
      ∀ (u : V → D) (v : E → D),
        (∀ i, (u i).1 ^ 2 + (u i).2 ^ 2 = 1) → (∀ e : E, legal (u e.val.1) (v e) ∨ legal (u e.val.2) (v e)) → realizable v →
        ∃ l r : V → D, ∃ w : E → ℝ,
          0 ≤ l ∧ 0 ≤ r ∧ 0 ≤ w ∧
          (∀ i, l i - r i = (div w (fun e => (v e).1) i, div w (fun e => (v e).2) i)) ∧
          (∑ i, ((r i).1 + (r i).2)) = 1 ∧
          2 * (467553 / 100000 : ℝ) ≤ (∑ i, ((l i).1 + (r i).1 + (l i).2 + (r i).2) * (|(u i).1| + |(u i).2|)) +
            ∑ e : E, w e * (h (u e.val.1) (v e) + h (u e.val.2) (v e))) :
    have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => (x5, x6) = (x1, x2) ∨ (x5, x6) = (-x1, -x2) ∨ (x5, x6) = (-x2, x1) ∨ (x5, x6) = (x2, -x1) ∨ (x5, x6) = (x3, x4) ∨ (x5, x6) = (-x3, -x4) ∨ (x5, x6) = (-x4, x3) ∨ (x5, x6) = (x4, -x3); have x2 : ℝ → ℝ → ℝ → ℝ → ℝ := fun (x2 x3 x4 x5 : ℝ) => |x2 * x4 + x3 * x5| + |-x3 * x4 + x2 * x5|; ∀ (x3 x4 : Fin (17 : ℕ) → ℝ) (x5 x6 : Fin (17 : ℕ) → Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x3 x7 ^ (2 : ℕ) + x4 x7 ^ (2 : ℕ) = (1 : ℝ)) → (∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → x1 (x3 x8) (x4 x8) (x3 x9) (x4 x9) (x5 x8 x9) (x6 x8 x9)) → (∀ (x9 : Fin (17 : ℕ)), x5 x9 x9 = (0 : ℝ) ∧ x6 x9 x9 = (0 : ℝ)) → ∃ (x10 : Fin (17 : ℕ) → ℝ) (x11 : Fin (17 : ℕ) → ℝ) (x12 : Fin (17 : ℕ) → ℝ) (x13 : Fin (17 : ℕ) → ℝ) (x14 : Fin (17 : ℕ) → Fin (17 : ℕ) → ℝ), (∀ (x15 : Fin (17 : ℕ)), (0 : ℝ) ≤ x10 x15 ∧ (0 : ℝ) ≤ x11 x15 ∧ (0 : ℝ) ≤ x12 x15 ∧ (0 : ℝ) ≤ x13 x15) ∧ (∀ (x15 x16 : Fin (17 : ℕ)), (0 : ℝ) ≤ x14 x15 x16) ∧ (∀ (x15 : Fin (17 : ℕ)), x10 x15 - x11 x15 = ∑ x16 : Fin (17 : ℕ), x14 x15 x16 * x5 x15 x16 - ∑ x16 : Fin (17 : ℕ), x14 x16 x15 * x5 x16 x15) ∧ (∀ (x15 : Fin (17 : ℕ)), x12 x15 - x13 x15 = ∑ x16 : Fin (17 : ℕ), x14 x15 x16 * x6 x15 x16 - ∑ x16 : Fin (17 : ℕ), x14 x16 x15 * x6 x16 x15) ∧ ∑ x15 : Fin (17 : ℕ), (x11 x15 + x13 x15) = (1 : ℝ) ∧ (2 : ℝ) * (467553 / 100000 : ℝ) ≤ ∑ x15 : Fin (17 : ℕ), (x10 x15 + x11 x15 + x12 x15 + x13 x15) * (|x3 x15| + |x4 x15|) + ∑ x15 : Fin (17 : ℕ), ∑ x16 : Fin (17 : ℕ), x14 x15 x16 * (x2 (x3 x15) (x4 x15) (x5 x15 x16) (x6 x15 x16) + x2 (x3 x16) (x4 x16) (x5 x15 x16) (x6 x15 x16)) := by
  classical
  have transport :
      let E := {ij : Fin 17 × Fin 17 // ij.1 < ij.2}
      let div (w v : E → ℝ) (i : Fin 17) :=
        (∑ e : E, if e.val.1 = i then w e * v e else 0) -
          ∑ e : E, if e.val.2 = i then w e * v e else 0
      ∀ (w : E → ℝ), (∀ e, 0 ≤ w e) → ∃ m : Fin 17 → Fin 17 → ℝ,
        (∀ i j, 0 ≤ m i j) ∧ (∀ e : E, m e.val.1 e.val.2 = w e) ∧ (∀ i j, j ≤ i → m i j = 0) ∧
        (∀ (f : Fin 17 → Fin 17 → ℝ) (i : Fin 17), (∑ j, m i j * f i j) - (∑ j, m j i * f j i) =
          div w (fun e => f e.val.1 e.val.2) i) ∧
        ∀ (f : Fin 17 → Fin 17 → ℝ), (∑ i, ∑ j, m i j * f i j) = ∑ e : E, w e * f e.val.1 e.val.2 := by
    classical
    intro E div w hw
    let m (i j : Fin 17) : ℝ := ∑ e : E, if e.val.1 = i ∧ e.val.2 = j then w e else 0
    have term (f : Fin 17 → Fin 17 → ℝ) (i j : Fin 17) : m i j * f i j =
        ∑ e : E, if e.val.1 = i ∧ e.val.2 = j then w e * f e.val.1 e.val.2 else 0 := by
      dsimp only [m]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : e.val.1 = i ∧ e.val.2 = j
      · simp [h.1, h.2]
      · simp only [ite_eq_right h, zero_mul]
    have rowSum (f : Fin 17 → Fin 17 → ℝ) (i : Fin 17) : (∑ j, m i j * f i j) =
        ∑ e : E, if e.val.1 = i then w e * f e.val.1 e.val.2 else 0 := by
      simp_rw [term]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hi : e.val.1 = i <;> simp [hi]
    have colSum (f : Fin 17 → Fin 17 → ℝ) (i : Fin 17) : (∑ j, m j i * f j i) =
        ∑ e : E, if e.val.2 = i then w e * f e.val.1 e.val.2 else 0 := by
      simp_rw [term]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hi : e.val.2 = i <;> simp [hi]
    refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      exact Finset.sum_nonneg (fun e _ => by split <;> first | exact hw e | exact le_rfl)
    · intro e
      calc
        m e.val.1 e.val.2 = ∑ k : E, if k = e then w k else 0 := by
          apply Finset.sum_congr rfl
          intro k _
          have iff : (k.val.1 = e.val.1 ∧ k.val.2 = e.val.2) ↔ k = e :=
            ⟨fun h => Subtype.ext (Prod.ext h.1 h.2), fun h => by subst k; exact ⟨rfl,rfl⟩⟩
          simp only [iff]
        _ = w e := by simp
    · intro i j hji
      apply Finset.sum_eq_zero
      intro e _
      apply ite_eq_right
      rintro ⟨hi,hj⟩
      have h := e.property
      rw [hi,hj] at h
      exact h.not_ge hji
    · intro f i
      rw [rowSum,colSum]
    · intro f
      simp_rw [rowSum]
      rw [Finset.sum_comm]
      simp
  intro axis originalWidth a b nx ny unit allowed _
  let E := {ij : Fin 17 × Fin 17 // ij.1 < ij.2}
  let dot (u v : ℝ × ℝ) := u.1 * v.1 + u.2 * v.2
  let legal (u n : ℝ × ℝ) := n = u ∨ n = -u ∨ n = (-u.2,u.1) ∨ n = (u.2,-u.1)
  let h (u n : ℝ × ℝ) := |dot u n| + |dot (-u.2,u.1) n|
  let div (w v : E → ℝ) (i : Fin 17) :=
    (∑ e : E, if e.val.1 = i then w e * v e else 0) -
      ∑ e : E, if e.val.2 = i then w e * v e else 0
  let realizable (v : E → ℝ × ℝ) := ∃ c : Fin 17 → ℝ × ℝ, ∀ e : E, 0 < dot (v e) (c e.val.2 - c e.val.1)
  let u : Fin 17 → ℝ × ℝ := fun i => (a i,b i)
  let v : E → ℝ × ℝ := fun e => (nx e.val.1 e.val.2, ny e.val.1 e.val.2)
  have adm : ∀ e : E, legal (u e.val.1) (v e) ∨ legal (u e.val.2) (v e) := by
    intro e
    have ha := allowed e.val.1 e.val.2 e.property.ne
    have np (x y : ℝ) : -(x,y) = (-x,-y) := rfl
    simpa only [legal, u, v, axis, np, or_assoc] using ha
  have unit_axis (p q : ℝ × ℝ) (hp : p.1 ^ 2 + p.2 ^ 2 = 1) (hq : legal p q) : q.1 ^ 2 + q.2 ^ 2 = 1 := by
    rcases hq with he | he | he | he
    · rw [he]; exact hp
    · rw [he]; change (-p.1) ^ 2 + (-p.2) ^ 2 = 1; nlinarith only [hp]
    · rw [he]; change (-p.2) ^ 2 + p.1 ^ 2 = 1; nlinarith only [hp]
    · rw [he]; change p.2 ^ 2 + (-p.1) ^ 2 = 1; nlinarith only [hp]
  have vunit (e : E) : (v e).1 ^ 2 + (v e).2 ^ 2 = 1 := by
    obtain h₁ | h₂ := adm e
    · exact unit_axis _ _ (unit e.val.1) h₁
    · exact unit_axis _ _ (unit e.val.2) h₂
  have width (p q : ℝ × ℝ) (hp : p.1 ^ 2 + p.2 ^ 2 = 1) (hq : q.1 ^ 2 + q.2 ^ 2 = 1) : 1 ≤ h p q := by
    let X := dot p q
    let Y := dot (-p.2,p.1) q
    have square : X ^ 2 + Y ^ 2 = 1 := calc
      _ = (p.1 ^ 2 + p.2 ^ 2) * (q.1 ^ 2 + q.2 ^ 2) := by dsimp only [X,Y,dot]; ring
      _ = _ := by rw [hp,hq,mul_one]
    change 1 ≤ |X| + |Y|
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (add_nonneg (abs_nonneg X) (abs_nonneg Y))).mp
    nlinarith only [square, sq_abs X, sq_abs Y, mul_nonneg (abs_nonneg X) (abs_nonneg Y)]
  have certificate :
      ∃ l r : Fin 17 → ℝ × ℝ, ∃ w : E → ℝ,
        0 ≤ l ∧ 0 ≤ r ∧ 0 ≤ w ∧
        (∀ i, l i - r i = (div w (fun e => (v e).1) i, div w (fun e => (v e).2) i)) ∧
        (∑ i, ((r i).1 + (r i).2)) = 1 ∧
        2 * (467553 / 100000 : ℝ) ≤ (∑ i, ((l i).1 + (r i).1 + (l i).2 + (r i).2) * (|(u i).1| + |(u i).2|)) +
          ∑ e : E, w e * (h (u e.val.1) (v e) + h (u e.val.2) (v e)) := by
    by_cases feasible : realizable v
    · exact orderedTypes u v unit adm feasible
    · obtain ⟨w,hw,hMass,hBal⟩ := stress v feasible
      let k : Fin 17 → ℝ := fun i => if i = 0 then 1 else 0
      let bnd : Fin 17 → ℝ × ℝ := fun i => (k i,0)
      have hk (i : Fin 17) : 0 ≤ k i := by dsimp only [k]; split <;> norm_num
      have hb : 0 ≤ bnd := fun i => ⟨hk i, le_rfl⟩
      have scaled (g : E → ℝ) (i : Fin 17) : div (fun e => 5 * w e) g i = 5 * div w g i := by
        simp only [div, mul_sub, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
      refine ⟨bnd,bnd,(fun e => 5 * w e),hb,hb,(fun e => mul_nonneg (by norm_num) (hw e)),?_,?_,?_⟩
      · intro i
        have bx : div w (fun e => (v e).1) i = 0 := (hBal i).1
        have by' : div w (fun e => (v e).2) i = 0 := (hBal i).2
        simp only [sub_self, scaled, bx, by', mul_zero] <;> rfl
      · simp [bnd,k]
      · have edgeFloor (e : E) : 2 ≤ h (u e.val.1) (v e) + h (u e.val.2) (v e) := by
          linarith only [width (u e.val.1) (v e) (unit e.val.1) (vunit e), width (u e.val.2) (v e) (unit e.val.2) (vunit e)]
        have edges : (10 : ℝ) ≤ ∑ e : E, 5 * w e * (h (u e.val.1) (v e) + h (u e.val.2) (v e)) := calc
          (10 : ℝ) = 10 * ∑ e : E, w e := by rw [hMass, mul_one]
          _ = ∑ e : E, 5 * w e * 2 := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring
          _ ≤ _ := Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (edgeFloor e) (mul_nonneg (by norm_num) (hw e)))
        have boundary : 0 ≤ ∑ i : Fin 17, ((bnd i).1 + (bnd i).1 + (bnd i).2 + (bnd i).2) * (|(u i).1| + |(u i).2|) := by
          exact Finset.sum_nonneg (fun i _ => mul_nonneg (add_nonneg (add_nonneg (add_nonneg (hb i).1 (hb i).1) (hb i).2) (hb i).2) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
        linarith only [boundary,edges]
  obtain ⟨l,r,w,hl,hr,hw,bal,normal,pay⟩ := certificate
  obtain ⟨m,hm,_,_,transfer,total⟩ := transport w hw
  refine ⟨(fun i => (l i).1),(fun i => (r i).1),(fun i => (l i).2),(fun i => (r i).2),m,
    (fun i => ⟨(hl i).1,(hr i).1,(hl i).2,(hr i).2⟩),hm,?_,?_,normal,?_⟩
  · intro i
    exact (congrArg Prod.fst (bal i)).trans (transfer nx i).symm
  · intro i
    exact (congrArg Prod.snd (bal i)).trans (transfer ny i).symm
  · let cost (i j : Fin 17) := originalWidth (a i) (b i) (nx i j) (ny i j) + originalWidth (a j) (b j) (nx i j) (ny i j)
    change 2 * (467553 / 100000 : ℝ) ≤ (∑ i, ((l i).1 + (r i).1 + (l i).2 + (r i).2) * (|a i| + |b i|)) + ∑ i, ∑ j, m i j * cost i j
    rw [total cost]
    exact pay
