import Mathlib
import Conjectures.Goldbach.QuarticSquareSlice

open scoped BigOperators
noncomputable section

namespace QuarticRemainderWindow
def moment (a : Fin 4 → ℤ) (j : ℕ) : ℤ := ∑ i, a i ^ j

theorem characteristic_identity (a : Fin 4 → ℤ) (t : ℤ) :
    24 * (∏ i : Fin 4, (t - a i)) =
      24*t^4 - 24*moment a 1*t^3 +
      12*((moment a 1)^2 - moment a 2)*t^2 -
      4*((moment a 1)^3 - 3*moment a 1*moment a 2 + 2*moment a 3)*t +
      (moment a 1)^4 - 6*(moment a 1)^2*moment a 2 + 3*(moment a 2)^2 +
      8*moment a 1*moment a 3 - 6*moment a 4 := by
  simp only [moment, Fin.sum_univ_four, Fin.prod_univ_four, pow_one]
  ring

def tuples (A : Finset ℕ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset (fun _ => A)

def value (P : Polynomial ℤ) (a : Fin 4 → ℕ) : ℤ :=
  ∑ i, P.eval (a i : ℤ)

end QuarticRemainderWindow

namespace QuarticRemainderDifference
theorem quartic_eval (P : Polynomial ℤ) (hP : P.natDegree = 4) (y : ℤ) :
    P.eval y = P.coeff 0 + P.coeff 1*y + P.coeff 2*y^2 +
      P.coeff 3*y^3 + P.coeff 4*y^4 := by
  rw [Polynomial.eval_eq_sum_range,hP]
  simp [Finset.sum_range_succ]

def signedDivisors (h : ℤ) : Finset ℤ :=
  (h.natAbs.divisors.image (fun n : ℕ => (n : ℤ))) ∪
  (h.natAbs.divisors.image (fun n : ℕ => -(n : ℤ)))

theorem signedDivisors_card (h : ℤ) :
    (signedDivisors h).card ≤ 2*h.natAbs.divisors.card := by
  unfold signedDivisors
  calc
    _ ≤ (h.natAbs.divisors.image (fun n : ℕ => (n : ℤ))).card +
        (h.natAbs.divisors.image (fun n : ℕ => -(n : ℤ))).card := Finset.card_union_le _ _
    _ ≤ h.natAbs.divisors.card + h.natAbs.divisors.card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by omega

theorem signedDivisors_ne_zero (h u : ℤ) (hu : u ∈ signedDivisors h) : u ≠ 0 := by
  rcases Finset.mem_union.mp hu with hp | hn
  · obtain ⟨n,hdiv,rfl⟩ := Finset.mem_image.mp hp
    have hpos := Nat.pos_of_mem_divisors hdiv
    omega
  · obtain ⟨n,hdiv,rfl⟩ := Finset.mem_image.mp hn
    have hpos := Nat.pos_of_mem_divisors hdiv
    omega

theorem mem_signedDivisors (h u : ℤ) (hh : h ≠ 0) (hd : u ∣ h) :
    u ∈ signedDivisors h := by
  have hn : u.natAbs ∈ h.natAbs.divisors := by
    rw [Nat.mem_divisors]
    rcases hd with ⟨v,hv⟩
    refine ⟨⟨v.natAbs,?_⟩,Int.natAbs_ne_zero.mpr hh⟩
    rw [← Int.natAbs_mul,← hv]
  by_cases hp : 0 ≤ u
  · apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨u.natAbs,hn,?_⟩
    simpa only [Int.natCast_natAbs,abs_of_nonneg hp]
  · apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨u.natAbs,hn,?_⟩
    simp only [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hp),neg_neg]

end QuarticRemainderDifference

namespace QuarticRemainderCenteredFiber
theorem divisor_bound_scaled_four (size : ℕ) (η : ℝ) (hη : 0<η) :
    ∃ B : ℝ, 0<B ∧ ∀ M : ℕ, 2≤M → ∀ h : ℤ,
      h.natAbs ≤ size*M^4 → (h.natAbs.divisors.card:ℝ) ≤ B*(M:ℝ)^η := by
  obtain ⟨B,hB,hdiv⟩ := Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound
    (η/4) (by positivity)
  refine ⟨B*((size+1:ℕ):ℝ)^(η/4),by positivity,?_⟩
  intro M hM h hh
  have hh' : h.natAbs ≤ (size+1)*M^4 := hh.trans (Nat.mul_le_mul_right _ (by omega))
  have hr : (h.natAbs:ℝ) ≤ ((size+1:ℕ):ℝ)*(M:ℝ)^4 := by exact_mod_cast hh'
  calc
    _ ≤ B*(h.natAbs:ℝ)^(η/4) := hdiv h.natAbs
    _ ≤ B*(((size+1:ℕ):ℝ)*(M:ℝ)^4)^(η/4) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr (by positivity)) hB.le
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      rw [← Real.rpow_natCast (M:ℝ) 4,← Real.rpow_mul (by positivity)]
      norm_num only [Nat.cast_ofNat]
      rw [show (4:ℝ)*(η/4)=η by ring]
      ring

end QuarticRemainderCenteredFiber


open scoped BigOperators
noncomputable section

namespace BalancedMomentsCore
open QuarticRemainderWindow QuarticRemainderDifference

def lift (a : Fin 4 → ℕ) : Fin 4 → ℤ := fun i => a i
def B (P : Polynomial ℤ) : ℤ := 4 * P.coeff 4
def anchor (P : Polynomial ℤ) (a : Fin 4 → ℕ) : ℤ :=
  B P * moment (lift a) 1 + 3 * P.coeff 3
def factor (P : Polynomial ℤ) (a b : Fin 4 → ℕ) (i : Fin 4) : ℤ :=
  anchor P a - B P * (b i : ℤ)
def productValue (P : Polynomial ℤ) (a : Fin 4 → ℕ) : ℤ :=
  ∏ i, factor P a a i

theorem scale_moment (a : Fin 4 → ℤ) (c : ℤ) (j : ℕ) :
    moment (fun i => c*a i) j = c^j * moment a j := by
  simp [moment, mul_pow, Finset.mul_sum]

theorem product_identity (P : Polynomial ℤ) (hP : P.natDegree=4)
    (a b : Fin 4 → ℕ)
    (h1 : moment (lift a) 1 = moment (lift b) 1)
    (h2 : moment (lift a) 2 = moment (lift b) 2)
    (he : value P a = value P b) :
    productValue P a = ∏ i, factor P a b i := by
  have heval : value P a - value P b =
      P.coeff 4*(moment (lift a) 4-moment (lift b) 4)+
      P.coeff 3*(moment (lift a) 3-moment (lift b) 3)+
      P.coeff 2*(moment (lift a) 2-moment (lift b) 2)+
      P.coeff 1*(moment (lift a) 1-moment (lift b) 1) := by
    simp only [value, quartic_eval P hP, moment, lift, Fin.sum_univ_four]
    ring
  rw [he,sub_self,h1,h2,sub_self,sub_self,mul_zero,mul_zero,add_zero,add_zero] at heval
  have ha := characteristic_identity (fun i => B P * lift a i) (anchor P a)
  have hb := characteristic_identity (fun i => B P * lift b i) (anchor P a)
  simp only [scale_moment] at ha hb
  change (∏ i, (anchor P a - B P * (a i:ℤ))) = ∏ i, (anchor P a - B P * (b i:ℤ))
  dsimp only [B,anchor] at ha hb ⊢
  simp only [h1,h2] at ha hb ⊢
  apply mul_left_cancel₀ (by norm_num : (24:ℤ) ≠ 0)
  dsimp only [lift] at ha hb heval ⊢
  linear_combination ha-hb+24*(4*P.coeff 4)^3*heval

theorem B_ne_zero (P : Polynomial ℤ) (hP : P.natDegree=4) : B P ≠ 0 := by
  have h4 : P.coeff 4 ≠ 0 := by
    rw [← hP,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hP)
  exact mul_ne_zero (by norm_num) h4

theorem product_nonzero (P : Polynomial ℤ) (hP : P.natDegree=4)
    (a b : Fin 4 → ℕ)
    (he : productValue P a = ∏ i, factor P a b i)
    (hne : ∀ i j, a i ≠ b j) : productValue P a ≠ 0 := by
  intro hz
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hz
  have hb : (∏ i, factor P a b i) = 0 := he.symm.trans hz
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hb
  have hmul : B P*(a i:ℤ) = B P*(b j:ℤ) := by
    dsimp only [factor] at hi hj
    omega
  have hcast := (mul_left_cancel₀ (B_ne_zero P hP)) hmul
  exact hne i j (by exact_mod_cast hcast)

def fiber (P : Polynomial ℤ) (a : Fin 4 → ℕ) (A : Finset ℕ) : Finset (Fin 4 → ℕ) :=
  (tuples A).filter (fun b =>
    moment (lift a) 1 = moment (lift b) 1 ∧
    moment (lift a) 2 = moment (lift b) 2 ∧ value P a = value P b ∧
    ∀ i j, a i ≠ b j)

theorem fiber_bound (P : Polynomial ℤ) (hP : P.natDegree=4)
    (a : Fin 4 → ℕ) (A : Finset ℕ) :
    (fiber P a A).card ≤ (2*(productValue P a).natAbs.divisors.card)^4 := by
  classical
  by_cases hn : (fiber P a A).Nonempty
  · obtain ⟨b,hb⟩ := hn
    obtain ⟨_,h1,h2,he,hne⟩ := Finset.mem_filter.mp hb
    have hN := product_nonzero P hP a b (product_identity P hP a b h1 h2 he) hne
    let D := signedDivisors (productValue P a)
    let T := Fintype.piFinset (fun _ : Fin 4 => D)
    have hm : Set.MapsTo (factor P a) (fiber P a A) T := by
      intro b hb
      obtain ⟨_,h1,h2,he,_⟩ := Finset.mem_filter.mp hb
      apply Fintype.mem_piFinset.mpr
      intro i
      apply mem_signedDivisors _ _ hN
      rw [product_identity P hP a b h1 h2 he]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hi : Set.InjOn (factor P a) (fiber P a A) := by
      intro b hb c hc he
      funext i
      have hi := congrFun he i
      dsimp only [factor] at hi
      have hmul : B P*(b i:ℤ)=B P*(c i:ℤ) := by omega
      have hcast := (mul_left_cancel₀ (B_ne_zero P hP)) hmul
      exact_mod_cast hcast
    calc
      (fiber P a A).card ≤ T.card := Finset.card_le_card_of_injOn _ hm hi
      _ = D.card^4 := by simp [T,Fintype.card_piFinset]
      _ ≤ (2*(productValue P a).natAbs.divisors.card)^4 :=
        Nat.pow_le_pow_left (signedDivisors_card _) 4
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

def sizeFactor (P : Polynomial ℤ) : ℕ :=
  16*(P.coeff 4).natAbs+3*(P.coeff 3).natAbs+1

theorem product_size (P : Polynomial ℤ) (M : ℕ) (hM : 2≤M)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M)
    (a : Fin 4 → ℕ) (ha : a ∈ tuples A) :
    (productValue P a).natAbs ≤ (sizeFactor P)^4*M^4 := by
  have hai (i : Fin 4) : 0 ≤ (a i:ℤ) ∧ (a i:ℤ) ≤ M := by
    have hi := hA (Fintype.mem_piFinset.mp ha i)
    simp only [Finset.mem_Icc] at hi
    constructor <;> omega
  have hs : 0 ≤ moment (lift a) 1 ∧ moment (lift a) 1 ≤ 4*(M:ℤ) := by
    simp only [moment, lift, Fin.sum_univ_four, pow_one]
    constructor <;> linarith [(hai 0).1,(hai 0).2,(hai 1).1,(hai 1).2,
      (hai 2).1,(hai 2).2,(hai 3).1,(hai 3).2]
  have hfactor (i : Fin 4) : (factor P a a i).natAbs ≤ sizeFactor P*M := by
    have hd : |moment (lift a) 1-(a i:ℤ)| ≤ 4*(M:ℤ) := by
      apply abs_le.mpr
      have hi := hai i
      constructor <;> omega
    have he : factor P a a i = B P*(moment (lift a) 1-(a i:ℤ))+3*P.coeff 3 := by
      dsimp only [factor,anchor]
      ring
    have habs : |factor P a a i| ≤ (sizeFactor P:ℤ)*(M:ℤ) := by
      rw [he]
      have hm := mul_le_mul_of_nonneg_left hd (abs_nonneg (B P))
      have hc := abs_add_le (B P*(moment (lift a) 1-(a i:ℤ))) (3*P.coeff 3)
      simp only [abs_mul] at hc
      have hB : |B P| = 4*|P.coeff 4| := by simp [B,abs_mul]
      rw [hB] at hm hc
      norm_num only [abs_of_nonneg (by norm_num : (0:ℤ) ≤ 3)] at hc
      have hK : (sizeFactor P:ℤ)=16*|P.coeff 4|+3*|P.coeff 3|+1 := by
        simp [sizeFactor]
      rw [hK]
      have hp := mul_nonneg (abs_nonneg (P.coeff 3)) (show (0:ℤ)≤(M:ℤ)-1 by omega)
      nlinarith
    have hh : ((factor P a a i).natAbs:ℤ) ≤ ((sizeFactor P*M:ℕ):ℤ) := by
      simpa only [Int.natCast_natAbs,Nat.cast_mul] using habs
    exact_mod_cast hh
  calc
    (productValue P a).natAbs = ∏ i, (factor P a a i).natAbs := by
      simp [productValue,Fin.prod_univ_four,Int.natAbs_mul]
    _ ≤ ∏ _i : Fin 4, (sizeFactor P*M) :=
      Finset.prod_le_prod (fun i _ => hfactor i)
    _ = (sizeFactor P)^4*M^4 := by simp [mul_pow]

theorem fiber_uniform (P : Polynomial ℤ) (hP : P.natDegree=4)
    (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 M → ∀ a ∈ tuples A,
      ((fiber P a A).card:ℝ) ≤ C*(M:ℝ)^ε := by
  obtain ⟨D,hD,hdiv⟩ := QuarticRemainderCenteredFiber.divisor_bound_scaled_four
    ((sizeFactor P)^4) (ε/4) (by positivity)
  refine ⟨(2*D)^4,by positivity,?_⟩
  intro M hM A hA a ha
  have hf : ((fiber P a A).card:ℝ) ≤ (2*((productValue P a).natAbs.divisors.card:ℝ))^4 := by
    exact_mod_cast fiber_bound P hP a A
  have hd := hdiv M hM (productValue P a) (product_size P M hM A hA a ha)
  have hp : (((M:ℝ)^(ε/4))^4) = (M:ℝ)^ε := by
    rw [← Real.rpow_natCast ((M:ℝ)^(ε/4)) 4,
      ← Real.rpow_mul (by positivity : 0≤(M:ℝ))]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  calc
    ((fiber P a A).card:ℝ) ≤ (2*((productValue P a).natAbs.divisors.card:ℝ))^4 := hf
    _ ≤ (2*(D*(M:ℝ)^(ε/4)))^4 := by gcongr
    _ = (2*D)^4*(M:ℝ)^ε := by rw [← mul_assoc, mul_pow, hp]

def balancedCount (P : Polynomial ℤ) (A : Finset ℕ) : ℕ :=
  ∑ a ∈ tuples A, (fiber P a A).card

theorem balanced_count_uniform (P : Polynomial ℤ) (hP : P.natDegree=4)
    (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 M →
      (balancedCount P A:ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^4 := by
  obtain ⟨C,hC,hf⟩ := fiber_uniform P hP ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA
  calc
    (balancedCount P A:ℝ) = ∑ a ∈ tuples A, ((fiber P a A).card:ℝ) := by
      simp [balancedCount]
    _ ≤ ∑ _a ∈ tuples A, C*(M:ℝ)^ε := Finset.sum_le_sum (fun a ha => hf M hM A hA a ha)
    _ = C*(M:ℝ)^ε*(A.card:ℝ)^4 := by
      simp [tuples,Fintype.card_piFinset,mul_comm]

def allFiber (P : Polynomial ℤ) (a : Fin 4 → ℕ) (A : Finset ℕ) : Finset (Fin 4 → ℕ) :=
  (tuples A).filter (fun b => moment (lift a) 1 = moment (lift b) 1 ∧
    moment (lift a) 2 = moment (lift b) 2 ∧ value P a = value P b)

theorem allFiber_nonzero_bound (P : Polynomial ℤ) (hP : P.natDegree=4)
    (a : Fin 4 → ℕ) (A : Finset ℕ) (hN : productValue P a ≠ 0) :
    (allFiber P a A).card ≤ (2*(productValue P a).natAbs.divisors.card)^4 := by
  classical
  let D := signedDivisors (productValue P a)
  let T := Fintype.piFinset (fun _ : Fin 4 => D)
  have hm : Set.MapsTo (factor P a) (allFiber P a A) T := by
    intro b hb
    obtain ⟨_,h1,h2,he⟩ := Finset.mem_filter.mp hb
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_signedDivisors _ _ hN
    rw [product_identity P hP a b h1 h2 he]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hi : Set.InjOn (factor P a) (allFiber P a A) := by
    intro b hb c hc he
    funext i
    have hi := congrFun he i
    dsimp only [factor] at hi
    have hmul : B P*(b i:ℤ)=B P*(c i:ℤ) := by omega
    have hcast := (mul_left_cancel₀ (B_ne_zero P hP)) hmul
    exact_mod_cast hcast
  calc
    (allFiber P a A).card ≤ T.card := Finset.card_le_card_of_injOn _ hm hi
    _ = D.card^4 := by simp [T,Fintype.card_piFinset]
    _ ≤ (2*(productValue P a).natAbs.divisors.card)^4 := Nat.pow_le_pow_left (signedDivisors_card _) 4

theorem coordinate_le_sum_sub (b : Fin 4 → ℕ) (j k : Fin 4) (hne : k≠j) :
    (b k:ℤ) ≤ moment (lift b) 1-(b j:ℤ) := by
  fin_cases j <;> fin_cases k <;>
    simp_all [moment,lift,Fin.sum_univ_four] <;> omega

theorem allFiber_zero_bound (P : Polynomial ℤ) (hP : P.natDegree=4)
    (a : Fin 4 → ℕ) (A : Finset ℕ) (hN : productValue P a = 0) :
    (allFiber P a A).card ≤ (3*(P.coeff 3).natAbs+2)^4 := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hN
  have he : B P*(moment (lift a) 1-(a i:ℤ)) = -3*P.coeff 3 := by
    dsimp only [factor,anchor] at hi
    linear_combination hi
  have ht : moment (lift a) 1-(a i:ℤ) ≤ (3*(P.coeff 3).natAbs:ℕ) := by
    have hBpos : 0 < |B P| := abs_pos.mpr (B_ne_zero P hP)
    have hB1 : 1 ≤ |B P| := by omega
    have hm := mul_le_mul_of_nonneg_right hB1 (abs_nonneg (moment (lift a) 1-(a i:ℤ)))
    have hh := congrArg abs he
    rw [abs_mul,abs_mul] at hh
    norm_num only at hh
    have hab := le_abs_self (moment (lift a) 1-(a i:ℤ))
    simp only [Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs]
    nlinarith
  let D := insert (a i) (Finset.range (3*(P.coeff 3).natAbs+1))
  let T := Fintype.piFinset (fun _ : Fin 4 => D)
  have hs : allFiber P a A ⊆ T := by
    intro b hb
    obtain ⟨_,h1,h2,hv⟩ := Finset.mem_filter.mp hb
    have hz : (∏ j, factor P a b j)=0 := (product_identity P hP a b h1 h2 hv).symm.trans hN
    obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hz
    have hmul : B P*(b j:ℤ)=B P*(a i:ℤ) := by
      dsimp only [factor] at hi hj
      omega
    have hroot : b j=a i := by exact_mod_cast (mul_left_cancel₀ (B_ne_zero P hP)) hmul
    apply Fintype.mem_piFinset.mpr
    intro k
    apply Finset.mem_insert.mpr
    by_cases hk : k=j
    · left
      simpa [hk] using hroot
    · right
      have hcoord := coordinate_le_sum_sub b j k hk
      rw [← h1,hroot] at hcoord
      have hbound : b k ≤ 3*(P.coeff 3).natAbs := by exact_mod_cast hcoord.trans ht
      exact Finset.mem_range.mpr (by omega)
  have hcard : D.card ≤ 3*(P.coeff 3).natAbs+2 := by
    have hh := Finset.card_insert_le (a i) (Finset.range (3*(P.coeff 3).natAbs+1))
    simpa [D] using hh
  calc
    (allFiber P a A).card ≤ T.card := Finset.card_le_card hs
    _ = D.card^4 := by simp [T,Fintype.card_piFinset]
    _ ≤ (3*(P.coeff 3).natAbs+2)^4 := Nat.pow_le_pow_left hcard 4

theorem allFiber_uniform (P : Polynomial ℤ) (hP : P.natDegree=4)
    (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 M → ∀ a ∈ tuples A,
      ((allFiber P a A).card:ℝ) ≤ C*(M:ℝ)^ε := by
  obtain ⟨D,hD,hdiv⟩ := QuarticRemainderCenteredFiber.divisor_bound_scaled_four
    ((sizeFactor P)^4) (ε/4) (by positivity)
  let C0 : ℝ := (3*((P.coeff 3).natAbs:ℝ)+2)^4
  refine ⟨(2*D)^4+C0,by dsimp [C0]; positivity,?_⟩
  intro M hM A hA a ha
  have hpow : 1≤(M:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (show 1≤M by omega)) hε.le
  have hC0 : 0≤C0 := by dsimp [C0]; positivity
  by_cases hN : productValue P a=0
  · have hf : ((allFiber P a A).card:ℝ)≤C0 := by
      dsimp only [C0]
      exact_mod_cast allFiber_zero_bound P hP a A hN
    have hh := mul_le_mul_of_nonneg_left hpow hC0
    nlinarith [mul_nonneg (show 0≤(2*D)^4 by positivity) (show 0≤(M:ℝ)^ε by positivity)]
  · have hf : ((allFiber P a A).card:ℝ)≤(2*((productValue P a).natAbs.divisors.card:ℝ))^4 := by
      exact_mod_cast allFiber_nonzero_bound P hP a A hN
    have hd := hdiv M hM (productValue P a) (product_size P M hM A hA a ha)
    have hp : (((M:ℝ)^(ε/4))^4)=(M:ℝ)^ε := by
      rw [← Real.rpow_natCast ((M:ℝ)^(ε/4)) 4,← Real.rpow_mul (by positivity : 0≤(M:ℝ))]
      norm_num only [Nat.cast_ofNat]
      congr 1
      ring
    have hf' : ((allFiber P a A).card:ℝ)≤(2*D)^4*(M:ℝ)^ε := by
      calc
        _ ≤ (2*((productValue P a).natAbs.divisors.card:ℝ))^4 := hf
        _ ≤ (2*(D*(M:ℝ)^(ε/4)))^4 := by gcongr
        _ = (2*D)^4*(M:ℝ)^ε := by rw [← mul_assoc,mul_pow,hp]
    nlinarith [mul_nonneg hC0 (show 0≤(M:ℝ)^ε by positivity)]

def allBalancedCount (P : Polynomial ℤ) (A : Finset ℕ) : ℕ :=
  ∑ a ∈ tuples A, (allFiber P a A).card

def allBalancedPairs (P : Polynomial ℤ) (A : Finset ℕ) :=
  ((tuples A).product (tuples A)).filter (fun z =>
    moment (lift z.1) 1=moment (lift z.2) 1 ∧
    moment (lift z.1) 2=moment (lift z.2) 2 ∧ value P z.1=value P z.2)

theorem allBalancedCount_eq_card (P : Polynomial ℤ) (A : Finset ℕ) :
    allBalancedCount P A=(allBalancedPairs P A).card := by
  simp only [allBalancedCount,allBalancedPairs,allFiber,Finset.card_eq_sum_ones,
    Finset.sum_filter]
  exact (Finset.sum_product' _ _ _).symm

theorem all_balanced_count_uniform (P : Polynomial ℤ) (hP : P.natDegree=4)
    (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 M →
      ((allBalancedPairs P A).card:ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^4 := by
  obtain ⟨C,hC,hf⟩ := allFiber_uniform P hP ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA
  rw [← allBalancedCount_eq_card]
  calc
    (allBalancedCount P A:ℝ) = ∑ a ∈ tuples A, ((allFiber P a A).card:ℝ) := by
      simp [allBalancedCount]
    _ ≤ ∑ _a ∈ tuples A, C*(M:ℝ)^ε := Finset.sum_le_sum (fun a ha => hf M hM A hA a ha)
    _ = C*(M:ℝ)^ε*(A.card:ℝ)^4 := by simp [tuples,Fintype.card_piFinset,mul_comm]

end BalancedMomentsCore




theorem Conjectures.Cuts.Task17df1500af625b0fc7fa633c :
∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   (↑{x11 ∈ x10.product x10 | (∑ x12 : Fin (4 : ℕ), (↑(x11.1 x12) : ℤ) = ∑ x12 : Fin (4 : ℕ), (↑(x11.2 x12) : ℤ) ∧ ∑ x12 : Fin (4 : ℕ), (↑(x11.1 x12) : ℤ) ^ (2 : ℕ) = ∑ x12 : Fin (4 : ℕ), (↑(x11.2 x12) : ℤ) ^ (2 : ℕ)) ∧ ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ) := by
  intro P hP ε hε
  obtain ⟨C,hC,hbound⟩ := BalancedMomentsCore.all_balanced_count_uniform P hP ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA
  simpa only [BalancedMomentsCore.allBalancedPairs,QuarticRemainderWindow.tuples,
    QuarticRemainderWindow.moment,BalancedMomentsCore.lift,QuarticRemainderWindow.value,
    pow_one,and_assoc] using hbound M hM A hA
