import Mathlib
import Conjectures.SquarePacking.AxisDotCertificate

-- child 1 en: Choose rotations and signed separator normals for which every nonnegative balanced stress on at most 35 wall or pair constraints has nonpositive total demand.
-- child 1 zh: 选择旋转与有向分离法向量，使任意至多 35 条边界或分离约束上的非负平衡权重具有非正总需求。
-- child 2 en: For at most 35 linear inequalities in real center coordinates, absence of a nonnegative balanced stress with positive demand implies feasibility.
-- child 2 zh: 对至多 35 个实中心坐标线性不等式，若不存在需求为正的非负平衡权重，则该系统可行。

theorem Conjectures.Cuts.Cut77bb1069c522c33fa9cbf4ae
  (design :
    let Edge := {e : Fin 17 × Fin 17 // e.1 < e.2}
    let Row := (Fin 17 × Fin 4) ⊕ Edge
    let V := Fin 17 → ℝ × ℝ
    ∃ (a b : Fin 17 → ℝ) (p q : Edge → ℝ),
      let width := fun (i : Fin 17) (p q : ℝ) =>
        |p * a i + q * b i| + |q * a i - p * b i|
      let A : Row → V → ℝ := fun row c => Sum.elim
        (fun ik : Fin 17 × Fin 4 =>
          if ik.2 = 0 then 2 * (c ik.1).1 else if ik.2 = 1 then -2 * (c ik.1).1
          else if ik.2 = 2 then 2 * (c ik.1).2 else -2 * (c ik.1).2)
        (fun e : Edge => 2 * (p e * ((c e.val.2).1 - (c e.val.1).1) +
          q e * ((c e.val.2).2 - (c e.val.1).2))) row
      let B : Row → ℝ := Sum.elim
        (fun ik : Fin 17 × Fin 4 => |a ik.1| + |b ik.1| -
          (if ik.2 = 0 ∨ ik.2 = 2 then 0 else 2 * (9351/2000)))
        (fun e : Edge => width e.val.1 (p e) (q e) + width e.val.2 (p e) (q e))
      (∀ i, a i ^ 2 + b i ^ 2 = 1) ∧
      (∀ e, 0 < width e.val.1 (p e) (q e) ∧ 0 < width e.val.2 (p e) (q e)) ∧
      ∀ m : ℕ, m ≤ 35 → ∀ r : Fin m → Row, ∀ w : Fin m → ℝ,
        (∀ i, 0 ≤ w i) → (∀ c : V, ∑ i, w i * A (r i) c = 0) →
        ∑ i, w i * B (r i) ≤ 0)
  (farkas :
    let V := Fin 17 → ℝ × ℝ
    ∀ m : ℕ, m ≤ 35 → ∀ (A : Fin m → V → ℝ) (B : Fin m → ℝ),
      (∀ i (x y : V) (s t : ℝ), A i (s • x + t • y) = s*A i x + t*A i y) →
      (∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → (∀ c : V, ∑ i, w i * A i c = 0) →
        ∑ i, w i * B i ≤ 0) → ∃ c : V, ∀ i, B i ≤ A i c) :
  (let inside := fun (x y a b X Y : ℝ) => |a*(X-x)+b*(Y-y)| < 1/2 ∧ |(-b)*(X-x)+a*(Y-y)| < 1/2; let fits := fun (n : ℕ) (s : ℝ) => 0 ≤ s ∧ ∃ x y a b : Fin n → ℝ, (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2*x i ∧ |a i| + |b i| ≤ 2*(s-x i) ∧ |a i| + |b i| ≤ 2*y i ∧ |a i| + |b i| ≤ 2*(s-y i)) ∧ (∀ i j, i ≠ j → ∀ X Y : ℝ, inside (x i) (y i) (a i) (b i) X Y → ¬ inside (x j) (y j) (a j) (b j) X Y); fits 17 (9351/2000)) := by
  classical
  have separated (a b d f x y z t p q : ℝ)
      (unit₁ : a^2 + b^2 = 1) (unit₂ : d^2 + f^2 = 1)
      (pos₁ : 0 < |p*a+q*b| + |q*a-p*b|) (pos₂ : 0 < |p*d+q*f| + |q*d-p*f|)
      (gap : |p*a+q*b| + |q*a-p*b| + (|p*d+q*f| + |q*d-p*f|) ≤
        2 * (p*(z-x) + q*(t-y))) (X Y : ℝ)
      (h₁ : |a*(X-x)+b*(Y-y)| < 1/2 ∧ |(-b)*(X-x)+a*(Y-y)| < 1/2)
      (h₂ : |d*(X-z)+f*(Y-t)| < 1/2 ∧ |(-f)*(X-z)+d*(Y-t)| < 1/2) : False := by
    have reconstruct (a b x y : ℝ) (hu : a^2+b^2=1) :
        (x+a*(a*(X-x)+b*(Y-y))-b*((-b)*(X-x)+a*(Y-y)),
         y+b*(a*(X-x)+b*(Y-y))+a*((-b)*(X-x)+a*(Y-y))) = (X,Y) := by
      apply Prod.ext
      · change x+a*_ - b*_ = X
        linear_combination (X-x) * hu
      · change y+b*_ + a*_ = Y
        linear_combination (Y-y) * hu
    apply Conjectures.SquarePacking.AxisDotCertificate p q a b d f x y z t _ _ _ _
      h₁.1 h₁.2 h₂.1 h₂.2 (by dsimp only; linarith) (by dsimp only; linarith)
      (by dsimp only; linarith)
    exact (reconstruct a b x y unit₁).trans (reconstruct d f z t unit₂).symm
  let Edge := {e : Fin 17 × Fin 17 // e.1 < e.2}
  let Row := (Fin 17 × Fin 4) ⊕ Edge
  let V := Fin 17 → ℝ × ℝ
  obtain ⟨a,b,p,q,hd⟩ := design
  let width := fun (i : Fin 17) (p q : ℝ) =>
    |p * a i + q * b i| + |q * a i - p * b i|
  let A : Row → V → ℝ := fun row c => Sum.elim
    (fun ik : Fin 17 × Fin 4 =>
      if ik.2 = 0 then 2 * (c ik.1).1 else if ik.2 = 1 then -2 * (c ik.1).1
      else if ik.2 = 2 then 2 * (c ik.1).2 else -2 * (c ik.1).2)
    (fun e : Edge => 2 * (p e * ((c e.val.2).1 - (c e.val.1).1) +
      q e * ((c e.val.2).2 - (c e.val.1).2))) row
  let B : Row → ℝ := Sum.elim
    (fun ik : Fin 17 × Fin 4 => |a ik.1| + |b ik.1| -
      (if ik.2 = 0 ∨ ik.2 = 2 then 0 else 2 * (9351/2000)))
    (fun e : Edge => width e.val.1 (p e) (q e) + width e.val.2 (p e) (q e))
  change (∀ i, a i ^ 2 + b i ^ 2 = 1) ∧
    (∀ e : Edge, 0 < width e.val.1 (p e) (q e) ∧ 0 < width e.val.2 (p e) (q e)) ∧
    ∀ m : ℕ, m ≤ 35 → ∀ r : Fin m → Row, ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) →
      (∀ c : V, ∑ i, w i * A (r i) c = 0) → ∑ i, w i * B (r i) ≤ 0 at hd
  obtain ⟨unit,positive,stress⟩ := hd
  have linear (i : Row) (x y : V) (s t : ℝ) :
      A i (s • x + t • y) = s * A i x + t * A i y := by
    have fst (j : Fin 17) : ((s • x + t • y) j).1 = s * (x j).1 + t * (y j).1 := rfl
    have snd (j : Fin 17) : ((s • x + t • y) j).2 = s * (x j).2 + t * (y j).2 := rfl
    rcases i with ⟨j,k⟩ | e
    · fin_cases k <;> simp [A, fst, snd] <;> ring
    · simp [A, fst, snd]
      ring
  let F (i : Row) : Set V := {c | B i ≤ A i c}
  have convex (i : Row) : Convex ℝ (F i) := by
    intro x hx y hy s t hs ht hst
    change B i ≤ A i x at hx
    change B i ≤ A i y at hy
    change B i ≤ A i (s • x + t • y)
    rw [linear]
    calc
      B i = s * B i + t * B i := by rw [← add_mul, hst, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
  have dimV : Module.finrank ℝ V = 34 := by norm_num [V, Module.finrank_pi_fintype]
  obtain ⟨c,hc⟩ : (⋂ i ∈ (Finset.univ : Finset Row), F i).Nonempty := by
    apply Convex.helly_theorem' (𝕜 := ℝ) (fun i _ => convex i)
    intro I _ hI
    have hm : I.card ≤ 35 := by simpa [dimV] using hI
    let r (i : Fin I.card) : Row := (I.equivFin.symm i).val
    obtain ⟨c,h⟩ := farkas I.card hm (fun i => A (r i)) (fun i => B (r i))
      (fun i => linear (r i)) (stress I.card hm r)
    refine ⟨c, Set.mem_iInter₂.mpr ?_⟩
    intro i hi
    simpa [r,F] using h (I.equivFin ⟨i,hi⟩)
  have feasible (i : Row) : B i ≤ A i c := Set.mem_iInter₂.mp hc i (Finset.mem_univ _)
  dsimp only
  refine ⟨by norm_num, (fun i => (c i).1), (fun i => (c i).2), a, b, ?_, ?_⟩
  · intro i
    have wall (k : Fin 4) := feasible (Sum.inl (i,k))
    have w₀ := wall 0
    have w₁ := wall 1
    have w₂ := wall 2
    have w₃ := wall 3
    norm_num [A,B] at w₀ w₁ w₂ w₃
    exact ⟨unit i, by linarith, by linarith, by linarith, by linarith⟩
  · have disjoint (i j : Fin 17) (hij : i < j) (X Y : ℝ) :=
      let e : Edge := ⟨(i,j),hij⟩
      separated (a i) (b i) (a j) (b j) (c i).1 (c i).2 (c j).1 (c j).2
        (p e) (q e) (unit i) (unit j) (positive e).1 (positive e).2
        (feasible (Sum.inr e)) X Y
    intro i j hij X Y hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact disjoint i j h X Y hi hj
    · exact disjoint j i h X Y hj hi
