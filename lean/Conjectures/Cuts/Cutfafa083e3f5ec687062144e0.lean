import Mathlib

open Finset

theorem Conjectures.Cuts.Cutfafa083e3f5ec687062144e0
    -- child 1 en: For every target at least two, the Mangoldt convolution is bounded by the ordered prime-pair count times log squared, plus a constant times square root times log.
    -- child 1 zh: 每个至少为二的目标，其冯·曼戈尔特卷积不超过有序素数对数乘对数平方，再加常数倍的平方根乘对数。
    (hPowers : let W := fun m : ℕ => ∑ j ∈ range (m+1),
        ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (m-j)
      ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 2 ≤ m →
        W m ≤ (((Icc 2 m).filter (fun p => p.Prime ∧ (m-p).Prime)).card:ℝ)*(Real.log m)^2 +
          K*Real.sqrt m*Real.log m)
    -- child 2 en: Bound the exceptional indices of the weighted Goldbach convolution on twice the integral quotients of shifted squares by a fixed positive divisor.
    -- child 2 zh: 对移位平方被固定正整数整除所给出的整商，控制其两倍缺少冯·曼戈尔特卷积质量的指标数。
    (hSquares : let W := fun m : ℕ => ∑ j ∈ range (m+1),
        ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (m-j)
      ∀ d u : ℤ, 0 < d → ∃ c : ℝ, 0 < c ∧ ∀ H : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ S : Finset ℤ, S ⊆ Icc (-(M:ℤ)) (M:ℤ) →
        (∀ t ∈ S, ∃ m : ℤ, d*m = t^2+u ∧ (2*m ≤ (H:ℤ) ∨ W (2*m).toNat < c*((2*m:ℤ):ℝ))) →
        (S.card:ℝ) ≤ C*(M:ℝ)^(3/7+ε)) :
    (by
  classical
  let reps := fun z : ℤ => ((Finset.Icc 2 z.toNat).filter (fun p => Nat.Prime p ∧ Nat.Prime (z.toNat-p))).card
  exact ∀ P : Polynomial ℤ, P.natDegree = 2 → 0 < P.leadingCoeff → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    (((Finset.Icc 1 N).filter (fun n => let z := 2 * P.eval (n : ℤ); z ≤ 2 ∨ (reps z : ℝ) < c * (z : ℝ) / (Real.log (z : ℝ))^2)).card : ℝ) ≤ C*(N : ℝ)^((3 : ℝ)/7+ε)) := by
  classical
  intro reps P hdeg hlead
  let a := P.coeff 2
  let v := P.coeff 1
  let w := P.coeff 0
  let d := 4*a
  let u := 4*a*w-v^2
  let t := fun n : ℕ => 2*a*(n:ℤ)+v
  have ha : 0 < a := by simpa only [Polynomial.leadingCoeff,hdeg,a] using hlead
  have hd : 0 < d := by dsimp [d]; positivity
  have poly (n : ℕ) : P.eval (n:ℤ) = w+v*(n:ℤ)+a*(n:ℤ)^2 := by
    rw [Polynomial.eval_eq_sum_range' (n:=3) (by omega : P.natDegree < 3)]
    simp [sum_range_succ,w,v,a]
  have identity (n : ℕ) : d*P.eval (n:ℤ) = (t n)^2+u := by
    rw [poly]
    dsimp only [d,t,u]
    ring
  let W := fun m : ℕ => ∑ j ∈ range (m+1),
        ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (m-j)
  obtain ⟨K,hK,hW⟩ := hPowers
  obtain ⟨c,hc,hs⟩ := hSquares d u hd
  refine ⟨c/2,by linarith,?_⟩
  have hsmall : ∀ᶠ z : ℝ in Filter.atTop, ‖Real.log z‖ ≤ (c/(2*K))*‖z^(1/2:ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound (by positivity)
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hsmall)
  let H := max 3 T
  have err (m : ℕ) (hm : H < m) : K*Real.sqrt m*Real.log m ≤ c*(m:ℝ)/2 := by
    have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast (by dsimp [H] at hm; omega : 1 ≤ m)
    have h := hT m (by dsimp [H] at hm; omega)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hm1),Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),← Real.sqrt_eq_rpow] at h
    calc
      _ ≤ K*Real.sqrt m*((c/(2*K))*Real.sqrt m) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by
        have hsq := Real.sq_sqrt (Nat.cast_nonneg m)
        field_simp
        nlinarith only [hsq, congrArg (fun y : ℝ => K*(c*y)) hsq]
  intro ε hε
  obtain ⟨C,hC,hCount⟩ := hs H ε hε
  let B : ℕ := (2*a).natAbs+v.natAbs+1
  have hB : 1 ≤ B := by dsimp [B]; omega
  refine ⟨C*(B:ℝ)^(3/7+ε),by positivity,?_⟩
  intro N hN
  let bad := fun n : ℕ => let z := 2*P.eval (n:ℤ); z ≤ 2 ∨ (reps z:ℝ) < (c/2)*(z:ℝ)/(Real.log (z:ℝ))^2
  let U := (Icc 1 N).filter bad
  suffices bound : (U.card:ℝ) ≤ C*(B:ℝ)^(3/7+ε)*(N:ℝ)^(3/7+ε) by
    let failZ := fun n : ℤ => let z := 2*P.eval n; z ≤ 2 ∨ (reps z:ℝ) < (c/2)*(z:ℝ)/(Real.log (z:ℝ))^2
    let Z := (Icc 1 N).image (fun n : ℕ => (n:ℤ))
    have indices : ((Icc 1 N : Finset ℕ) >>= (fun n => pure (n:ℤ)) : Finset ℤ) = Z := by
      ext n
      simp [Z,Finset.bind_def,Finset.pure_def,Finset.sup_eq_biUnion,eq_comm]
    change (((((Icc 1 N : Finset ℕ) >>= (fun n => pure (n:ℤ)) : Finset ℤ)).filter failZ).card:ℝ) ≤ _
    rw [indices]
    have eq : Z.filter failZ = U.image (fun n : ℕ => (n:ℤ)) := by
      ext z
      simp only [Z,U,mem_filter,mem_image]
      constructor
      · rintro ⟨⟨n,hn,rfl⟩,hh⟩
        exact ⟨n,⟨hn,hh⟩,rfl⟩
      · rintro ⟨n,⟨hn,hh⟩,rfl⟩
        exact ⟨⟨n,hn,rfl⟩,hh⟩
    rw [eq,card_image_of_injective _ Nat.cast_injective]
    exact bound
  have hN' : (1:ℤ) ≤ N := by omega
  have hrange : U.image t ⊆ Icc (-(↑(B*N):ℤ)) (↑(B*N):ℤ) := by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    have hnN := (mem_Icc.mp (mem_filter.mp hn).1).2
    have hspos : 0 < 2*a := by omega
    have hBn : (B:ℤ) = 2*a+|v|+1 := by
      dsimp only [B]
      push_cast
      rw [abs_of_pos hspos]
    have hscale := mul_le_mul_of_nonneg_left (show (n:ℤ) ≤ N by exact_mod_cast hnN) hspos.le
    have hpad := mul_le_mul_of_nonneg_left hN' (abs_nonneg v)
    have hzero : 0 ≤ (2*a)*(n:ℤ) := mul_nonneg hspos.le (by positivity)
    simp only [mem_Icc,t,Nat.cast_mul,hBn]
    constructor <;> nlinarith only [hscale,hpad,hzero,neg_abs_le v,le_abs_self v,
      (Nat.cast_nonneg N : (0:ℤ) ≤ N),mul_nonneg hspos.le (show 0 ≤ (N:ℤ) by omega)]
  have hBN : N ≤ B*N := by simpa using Nat.mul_le_mul_right N hB
  have hmany := hCount (B*N) (hN.trans hBN)
    (U.image t) hrange (by
      intro y hy
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
      refine ⟨P.eval (n:ℤ),identity n,?_⟩
      let z : ℤ := 2*P.eval (n:ℤ)
      change z ≤ (H:ℤ) ∨ W z.toNat < c*(z:ℝ)
      by_cases hz : z ≤ (H:ℤ)
      · exact Or.inl hz
      · right
        have hm : H < z.toNat := by omega
        have he : (z.toNat:ℝ) = (z:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ z))
        have hz2 : 2 < z := by dsimp [H] at hz; omega
        have hrep := ((mem_filter.mp hn).2 : bad n)
        change z ≤ 2 ∨ (reps z:ℝ) < (c/2)*(z:ℝ)/(Real.log (z:ℝ))^2 at hrep
        have hl : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (by omega : (1:ℤ)<z))
        have hr := (lt_div_iff₀ (sq_pos_of_pos hl)).mp (hrep.resolve_left (by omega))
        have hw := hW z.toNat (by omega)
        have he' := err z.toNat hm
        change W z.toNat ≤ (reps z:ℝ)*(Real.log (z.toNat:ℝ))^2 + _ at hw
        rw [he] at hw he'
        linarith only [hw,he',hr])
  have inj : Function.Injective t := by
    intro n m h
    change 2*a*(n:ℤ)+v = 2*a*(m:ℤ)+v at h
    exact_mod_cast (mul_left_cancel₀ (by positivity : (2*a:ℤ) ≠ 0) (add_right_cancel h))
  rw [card_image_of_injective _ inj,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hmany
  simpa only [mul_assoc] using hmany
