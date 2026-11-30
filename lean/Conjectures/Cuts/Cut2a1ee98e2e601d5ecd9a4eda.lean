import Mathlib

-- child 1 zh: 保留每个奇素因子 p 整除 N 时的因子 (p−1)/(p−2)，给出中央五次根粗筛候选数的统一正下界。
-- child 1 en: Lower-bound the central fifth-rough count on the scale N times the full local singular product divided by log squared.
-- child 2 zh: 在同一局部尺度上，把立方根端点附近、重复因子及非互素的全部例外半素数对统一控制为任意小比例。
-- child 2 en: Make the total of the cube-root endpoint, repeated factors and noncoprime exceptions arbitrarily small on the singular-series scale by choosing a fixed exponent above one third.
-- child 3 zh: 对固定的 b∈(1/3,1/2)，把较小因子至少为 Nᵇ 的严格递增互素半素数对计数压到候选数的五分之二以下，正余量与 b 无关。
-- child 3 en: Give a saving below two fifths of the candidate count for the coprime strictly increasing interior pairs, with one saving for all fixed exponents between one third and one half.

theorem Conjectures.Cuts.Cut2a1ee98e2e601d5ecd9a4eda
    (mass : let C := fun N : ℕ => (Finset.range N).filter (fun p =>
      p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    let G := fun N : ℕ => ∏ p ∈ N.primeFactors.filter (fun p => 2<p), (1+1/((p:ℝ)-2))
    ∃ c : ℝ, 0<c ∧ ∃ T : ℕ, ∀ N ≥ T, Even N →
      c*(N:ℝ)*G N ≤ ((C N).card:ℝ)*(Real.log N)^2)
    (boundary : let H := fun N : ℕ => ((Finset.range N).product (Finset.range N)).filter (fun t =>
      t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ N < t.1^3 ∧
      N < 3*(t.1*t.2) ∧ 3*(t.1*t.2) < 2*N ∧ (N-t.1*t.2).Prime)
    let G := fun N : ℕ => ∏ p ∈ N.primeFactors.filter (fun p => 2<p), (1+1/((p:ℝ)-2))
    let interior := fun (N : ℕ) (b : ℝ) (t : ℕ × ℕ) =>
      t.1<t.2 ∧ (t.1*t.2).Coprime N ∧ (N:ℝ)^b ≤ (t.1:ℝ)
    ∀ ε : ℝ, 0<ε → ∃ b : ℝ, 1/3<b ∧ b<1/2 ∧ ∃ T : ℕ, ∀ N ≥ T, Even N →
      (((H N).filter (fun t => ¬ interior N b t)).card:ℝ)*(Real.log N)^2 ≤ ε*(N:ℝ)*G N)
    (bulk : let C := fun N : ℕ => (Finset.range N).filter (fun p =>
      p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    let H := fun N : ℕ => ((Finset.range N).product (Finset.range N)).filter (fun t =>
      t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ N < t.1^3 ∧
      N < 3*(t.1*t.2) ∧ 3*(t.1*t.2) < 2*N ∧ (N-t.1*t.2).Prime)
    let interior := fun (N : ℕ) (b : ℝ) (t : ℕ × ℕ) =>
      t.1<t.2 ∧ (t.1*t.2).Coprime N ∧ (N:ℝ)^b ≤ (t.1:ℝ)
    ∃ δ : ℝ, 0<δ ∧ ∀ b : ℝ, 1/3<b → b<1/2 → ∃ T : ℕ, ∀ N ≥ T, Even N →
      (((H N).filter (interior N b)).card:ℝ) ≤ (2/5-δ)*((C N).card:ℝ)) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧ x1 < (x1 - x2).minFac ^ (5 : ℕ)}; have x2 : ℕ → Finset (ℕ × ℕ) := fun (x2 : ℕ) => {x3 ∈ (Finset.range x2).product (Finset.range x2) | Nat.Prime x3.1 ∧ Nat.Prime x3.2 ∧ x3.1 ≤ x3.2 ∧ x2 < x3.1 ^ (3 : ℕ) ∧ x2 < (3 : ℕ) * (x3.1 * x3.2) ∧ (3 : ℕ) * (x3.1 * x3.2) < (2 : ℕ) * x2 ∧ Nat.Prime (x2 - x3.1 * x3.2)}; ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → (5 : ℝ) * ↑(x2 x4).card ≤ (2 : ℝ) * ↑(x1 x4).card) := by
  classical
  intro C H
  let G := fun N : ℕ => ∏ p ∈ N.primeFactors.filter (fun p => 2<p), (1+1/((p:ℝ)-2))
  let interior := fun (N : ℕ) (b : ℝ) (t : ℕ × ℕ) =>
      t.1<t.2 ∧ (t.1*t.2).Coprime N ∧ (N:ℝ)^b ≤ (t.1:ℝ)
  obtain ⟨c,hc,Tc,hm⟩ := mass
  obtain ⟨δ,hδ,hi⟩ := bulk
  obtain ⟨b,hlo,hhi,Te,hexc⟩ := boundary (δ*c) (mul_pos hδ hc)
  obtain ⟨Ti,hin⟩ := hi b hlo hhi
  refine ⟨max 2 (max Tc (max Te Ti)),?_⟩
  intro N hN he
  have h2 : 2≤N := (le_max_left _ _).trans hN
  have ht := (le_max_right 2 (max Tc (max Te Ti))).trans hN
  have ht' := (le_max_right Tc (max Te Ti)).trans ht
  let A := (H N).filter (interior N b)
  let B := (H N).filter (fun t => ¬ interior N b t)
  let L := (Real.log (N:ℝ))^2
  have lp : 0<L := sq_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1<N)))
  have den : c*(N:ℝ)*G N ≤ ((C N).card:ℝ)*L := hm N ((le_max_left _ _).trans ht) he
  have exc : (B.card:ℝ)*L ≤ (δ*c)*(N:ℝ)*G N := hexc N ((le_max_left _ _).trans ht') he
  have small : (B.card:ℝ) ≤ δ*((C N).card:ℝ) := by
    apply le_of_mul_le_mul_right _ lp
    calc
      _ ≤ (δ*c)*(N:ℝ)*G N := exc
      _ = δ*(c*(N:ℝ)*G N) := by ring
      _ ≤ δ*(((C N).card:ℝ)*L) := mul_le_mul_of_nonneg_left den hδ.le
      _ = _ := (mul_assoc _ _ _).symm
  have high : (A.card:ℝ) ≤ (2/5-δ)*((C N).card:ℝ) := hin N ((le_max_right _ _).trans ht') he
  have splitNat : A.card + B.card = (H N).card :=
    Finset.card_filter_add_card_filter_not (s := H N) (interior N b)
  have split : (A.card:ℝ) + (B.card:ℝ) = ((H N).card:ℝ) :=
    (Nat.cast_add A.card B.card).symm.trans (congrArg (fun x : ℕ => (x:ℝ)) splitNat)
  nlinarith only [split,small,high]
