import Mathlib

namespace WeycherSingleBlock
open Finset Filter
open scoped Classical
noncomputable section

def compatible (m : ℤ) (d a b : ℕ) : Prop := (d:ℤ) ∣ m - a - b

def represented (m : ℤ) (d a : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p:ℤ) + q = m ∧ Nat.mod p d = a



def badIndices (P : Polynomial ℤ) (N d a b : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter fun n =>
    compatible (2*P.eval (n:ℤ)) d a b ∧ ¬ represented (2*P.eval (n:ℤ)) d a



theorem absorb_log_power (c : ℝ) (j : ℕ) {η : ℝ} (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop, c*(1+Real.log n)^j ≤ (n:ℝ)^η := by
  have divb := ((isLittleO_log_rpow_rpow_atTop (j:ℝ) hη).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound
    (by positivity : 0 < 1/(max c 1 * 2^j))
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [divb,hlog] with n hb hn
  change 1 ≤ Real.log (n:ℝ) at hn
  have hm : 0 < max c 1 := zero_lt_one.trans_le (le_max_right ..)
  have hp : 0 < max c 1*2^j := by positivity
  have cut : (Real.log n)^j ≤ 1/(max c 1*2^j)*(n:ℝ)^η := by
    simpa only [Function.comp_apply, Real.rpow_natCast, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (zero_le_one.trans hn) j),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) η)] using hb
  calc
    _ ≤ max c 1 * (2*Real.log n)^j := mul_le_mul (le_max_left ..)
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
    _ = (max c 1*2^j)*(Real.log n)^j := by rw [mul_pow]; ring
    _ ≤ (max c 1*2^j)*(1/(max c 1*2^j)*(n:ℝ)^η) :=
      mul_le_mul_of_nonneg_left cut hp.le
    _ = _ := by field_simp



def indexBlock (P : Polynomial ℤ) (M d a b : ℕ) : Finset ℕ :=
  (badIndices P (2*M) d a b).filter (fun n => M ≤ n ∧ n < 2*M)

theorem log_window {N M : ℕ} (hm : 1≤M) (hn : 1≤N) (window : N ≤ M^2) (k : ℕ) :
    (1+Real.log N)^k ≤ (1+Real.log M)^(2*k) := by
  have m1 : (1:ℝ) ≤ M := by exact_mod_cast hm
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h := Real.log_le_log (zero_lt_one.trans_le n1)
    (show (N:ℝ)≤(M:ℝ)^2 by exact_mod_cast window)
  rw [Real.log_pow] at h
  norm_num at h
  rw [pow_mul]
  apply pow_le_pow_left₀ (by have := Real.log_nonneg n1; positivity)
  nlinarith [sq_nonneg (Real.log M)]

theorem log_blocks (N : ℕ) (hn : 1≤N) :
    ((Nat.log 2 N + 1:ℕ):ℝ) ≤ 3*(1+Real.log N) := by
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have lb := Real.natLog_le_logb N 2
  rw [Real.logb] at lb
  have hl : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have prod := (le_div_iff₀ (by linarith : (0:ℝ)<Real.log 2)).mp lb
  have pos := Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N)
  push_cast
  nlinarith [mul_nonneg pos (sub_nonneg.mpr hl),Real.log_nonneg n1]

theorem count_index_blocks {P : Polynomial ℤ} {N d a b k : ℕ} {C r : ℝ}
    (hn : 2≤N) (hd : (d:ℝ)≤(1+Real.log N)^k) (hc : 1≤C) (hr : 1/2≤r)
    (blocks : ∀ M : ℕ, 2≤M → M≤N → (d:ℝ)≤(1+Real.log M)^(2*k) →
      ((indexBlock P M d a b).card:ℝ) ≤ C*(M:ℝ)^r) :
    ((badIndices P N d a b).card:ℝ) ≤ 3*C*(1+Real.log N)*(N:ℝ)^r := by
  classical
  let S := badIndices P N d a b
  let J := range (Nat.log 2 N+1)
  let row := fun j : ℕ => S.filter (fun n => Nat.log 2 n=j)
  have n1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have non : 0≤r := by linarith
  have scope {n : ℕ} (h : n∈S) : n∈Icc 1 N := (mem_filter.mp h).1
  have member {n j : ℕ} (h : n∈row j) : n∈Ico (2^j) (2*(2^j)) := by
    obtain ⟨hs,hj⟩ := mem_filter.mp h
    have nz : n≠0 := by have := (mem_Icc.mp (scope hs)).1; omega
    have lo := Nat.pow_log_le_self 2 nz
    have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) n
    rw [hj] at lo hi
    exact mem_Ico.mpr ⟨lo,by simpa [pow_succ',Nat.succ_eq_add_one] using hi⟩
  have one (j : ℕ) (hj : j∈J) : ((row j).card:ℝ) ≤ C*(N:ℝ)^r := by
    let M := 2^j
    have m1 : 1≤M := Nat.one_le_pow _ _ (by decide)
    have mN : M≤N := (Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
      (Nat.le_of_lt_succ (mem_range.mp hj))).trans (Nat.pow_log_le_self 2 (by omega))
    by_cases sm : M^2≤N
    · have cap : (row j).card ≤ M := (card_le_card (show row j ⊆ Ico M (2*M) from
        fun _ h => member h)).trans (by simp; omega)
      have ms : (M:ℝ) ≤ Real.sqrt N := by
        apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
        exact_mod_cast sm
      calc
        _ ≤ (M:ℝ) := by exact_mod_cast cap
        _ ≤ Real.sqrt N := ms
        _ = (N:ℝ)^(1/2:ℝ) := Real.sqrt_eq_rpow _
        _ ≤ (N:ℝ)^r := Real.rpow_le_rpow_of_exponent_le n1 hr
        _ ≤ _ := (le_mul_iff_one_le_left (Real.rpow_pos_of_pos (zero_lt_one.trans_le n1) _)).mpr hc
    · have m2 : 2≤M := by by_contra! h; interval_cases M; omega
      have sub : row j ⊆ indexBlock P M d a b := by
        intro n h
        have hsrc := (mem_filter.mp h).1
        have hbox := mem_Ico.mp (member h)
        have hpos := (mem_Icc.mp (scope hsrc)).1
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,hbox.2.le⟩,(mem_filter.mp hsrc).2⟩,hbox⟩
      calc
        _ ≤ ((indexBlock P M d a b).card:ℝ) := by exact_mod_cast card_le_card sub
        _ ≤ C*(M:ℝ)^r := blocks M m2 mN (hd.trans (log_window m1 (by omega) (by omega) k))
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast mN) non) (zero_le_one.trans hc)
  have partition : (∑ j∈J, ((row j).card:ℝ)) = (S.card:ℝ) := by
    have h := sum_fiberwise_of_maps_to (t:=J) (g:=Nat.log 2) (s:=S)
      (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (scope hn)).2)))
      (fun _ => (1:ℝ))
    simpa [row] using h
  change (S.card:ℝ) ≤ _
  rw [←partition]
  calc
    _ ≤ ∑ _j ∈ J, C*(N:ℝ)^r := sum_le_sum one
    _ = ((Nat.log 2 N +1:ℕ):ℝ)*(C*(N:ℝ)^r) := by simp [J]
    _ ≤ (3*(1+Real.log N))*(C*(N:ℝ)^r) :=
      mul_le_mul_of_nonneg_right (log_blocks N (by omega)) (by positivity)
    _ = _ := by ring


theorem frozen_from_index_blocks (P : Polynomial ℤ)
    (blocks : ∀ h : ℕ, ∀ η : ℝ, 0<η →
      ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ d a b : ℕ, 2≤d →
      (d:ℝ)≤(1+Real.log M)^h → a<d → b<d → a.Coprime d → b.Coprime d →
      ((indexBlock P M d a b).card:ℝ) ≤ C*(M:ℝ)^(3/4+η:ℝ)) :
    ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → ∀ d a b : ℕ, 2≤d →
      (d:ℝ)≤(1+Real.log N)^k → a<d → b<d → a.Coprime d → b.Coprime d →
      let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ)
        ((d:ℤ)∣m-(a:ℤ)-(b:ℤ)) ∧ ¬∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
          (p:ℤ)+(q:ℤ)=m ∧ Nat.mod p d=a
      (((Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^(3/4+ε:ℝ) := by
  classical
  intro k ε hε
  obtain ⟨c,hc,each⟩ := blocks (2*k) (ε/2) (half_pos hε)
  let c' := max 1 c
  have c1 : 1≤c' := le_max_left ..
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (absorb_log_power (3*c') 1 (half_pos hε))
  refine ⟨(N₀:ℝ)+1,by positivity,?_⟩
  intro N hN d a b d1 hd ha hb ac bc
  suffices h : ((badIndices P N d a b).card:ℝ) ≤ ((N₀:ℝ)+1)*(N:ℝ)^(3/4+ε:ℝ) by
    refine le_trans (le_of_eq ?_) h
    apply congrArg (fun t : Finset ℕ => (t.card : ℝ))
    ext n
    simp only [badIndices, Finset.mem_filter]
    rfl
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have np := zero_lt_one.trans_le n1
  have power : (1:ℝ) ≤ (N:ℝ)^(3/4+ε:ℝ) := Real.one_le_rpow n1 (by linarith)
  by_cases above : N₀≤N
  · have row (M : ℕ) (m2 : 2≤M) (_ : M≤N) (dm : (d:ℝ)≤(1+Real.log M)^(2*k)) :
        ((indexBlock P M d a b).card:ℝ) ≤ c'*(M:ℝ)^(3/4+ε/2:ℝ) :=
      (each M m2 d a b d1 dm ha hb ac bc).trans (mul_le_mul_of_nonneg_right
        (le_max_right ..) (by positivity))
    have cost := count_index_blocks hN hd c1 (r:=3/4+ε/2) (by linarith) row
    have L := hN₀ N above
    rw [pow_one] at L
    calc
      _ ≤ 3*c'*(1+Real.log N)*(N:ℝ)^(3/4+ε/2:ℝ) := cost
      _ ≤ (N:ℝ)^(ε/2)*(N:ℝ)^(3/4+ε/2:ℝ) :=
        mul_le_mul_of_nonneg_right L (by positivity)
      _ = (N:ℝ)^(3/4+ε:ℝ) := by rw [←Real.rpow_add np]; congr 1; ring
      _ ≤ _ := (le_mul_iff_one_le_left (zero_lt_one.trans_le power)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) N₀])
  · have small : (badIndices P N d a b).card ≤ N :=
      (card_filter_le ..).trans (by simp)
    calc
      _ ≤ (N₀:ℝ) := by exact_mod_cast small.trans (by omega : N≤N₀)
      _ ≤ (N₀:ℝ)+1 := by linarith
      _ ≤ _ := (le_mul_iff_one_le_right (by positivity)).mpr power


def lowerHeight (P : Polynomial ℤ) := ∑ i ∈ range 4, (P.coeff i).natAbs
def upperFactor (P : Polynomial ℤ) := 16*(2*P.leadingCoeff.natAbs+1)

theorem polynomial_window (P : Polynomial ℤ) (degree : P.natDegree=4) (lead : 0<P.leadingCoeff)
    {M n : ℕ} (large : 2*lowerHeight P+1 ≤ M) (low : M≤n) (high : n≤2*M) :
    ((M^4:ℕ):ℤ) ≤ 2*P.eval (n:ℤ) ∧
    2*P.eval (n:ℤ) ≤ ((upperFactor P*M^4:ℕ):ℤ) := by
  have n1 : 1≤n := by omega
  have z1 : (1:ℤ)≤n := by exact_mod_cast n1
  have np := zero_le_one.trans z1
  let T := ∑ i ∈ range 4, P.coeff i*(n:ℤ)^i
  have sum : P.eval (n:ℤ) = T+P.leadingCoeff*(n:ℤ)^4 := by
    rw [Polynomial.eval_eq_sum_range,degree,sum_range_succ]
    rw [show P.coeff 4=P.leadingCoeff from degree ▸ P.coeff_natDegree]
  have ab : |T| ≤ (lowerHeight P:ℤ)*(n:ℤ)^3 := by
    calc
      _ ≤ ∑ i ∈ range 4, |P.coeff i*(n:ℤ)^i| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ range 4, (P.coeff i).natAbs*(n:ℤ)^3 := by
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul,abs_of_nonneg (pow_nonneg np i),Int.natCast_natAbs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ z1 (by have := mem_range.mp hi; omega)) (abs_nonneg _)
      _ = _ := by simp [lowerHeight,sum_mul]
  have th : 2*(lowerHeight P:ℤ) ≤ n := by exact_mod_cast (show 2*lowerHeight P≤n by omega)
  have len : 2*((lowerHeight P:ℤ)*(n:ℤ)^3) ≤ (n:ℤ)^4 := by
    convert mul_le_mul_of_nonneg_right th (pow_nonneg np 3) using 1 <;> ring
  have L : ((M^4:ℕ):ℤ) ≤ (n:ℤ)^4 := by exact_mod_cast Nat.pow_le_pow_left low 4
  have R : (n:ℤ)^4 ≤ 16*(M:ℤ)^4 := by
    calc
      _ ≤ (2*(M:ℤ))^4 := pow_le_pow_left₀ np (by exact_mod_cast high) 4
      _ = _ := by ring
  have lead1 : (1:ℤ)≤P.leadingCoeff := by omega
  have minor := abs_le.mp ab
  have big : (1:ℤ)*(n:ℤ)^4 ≤ P.leadingCoeff*(n:ℤ)^4 :=
    mul_le_mul_of_nonneg_right lead1 (pow_nonneg np 4)
  have coeff : 0≤2*P.leadingCoeff+1 := by omega
  have upper := mul_le_mul_of_nonneg_left R coeff
  rw [sum]
  refine ⟨L.trans (by nlinarith [minor.1]),?_⟩
  unfold upperFactor
  push_cast
  rw [abs_of_pos lead]
  nlinarith [minor.2]

def valueBlock (P : Polynomial ℤ) (M d a b X : ℕ) : Finset ℕ :=
  (indexBlock P M d a b).filter fun (n : ℕ) =>
    (X:ℤ) < 2*(2*P.eval (n:ℤ)) ∧ 2*P.eval (n:ℤ) ≤ (X:ℤ)

theorem value_cover {B U m : ℕ} (hB : 0<B) (hl : B ≤ m) (hu : m≤U*B) :
    ∃ z∈Icc 1 U, z*B < 2*m ∧ m≤z*B := by
  have hm : 0 < m := hB.trans_le hl
  let j := (m-1)/B
  have jlo : j*B ≤ m-1 := Nat.div_mul_le_self ..
  have jhi : m-1 < (j+1)*B := by
    have f : (m-1) % B < B := Nat.mod_lt _ hB
    have division_identity := Nat.mod_add_div (m-1) B
    dsimp [j]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm ((m-1)/B) B]
    omega
  have small : j<U := by
    by_contra! h
    have big := Nat.mul_le_mul_right B h
    omega
  refine ⟨j+1,mem_Icc.mpr ⟨Nat.succ_pos j,Nat.succ_le_of_lt small⟩,?_,by omega⟩
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem index_le_value_sum (P : Polynomial ℤ) (degree : P.natDegree=4) (lead : 0<P.leadingCoeff)
    {M d a b : ℕ} (large : 2*lowerHeight P+1 ≤ M) :
    (indexBlock P M d a b).card ≤
      ∑ z∈Icc 1 (upperFactor P), (valueBlock P M d a b (z*M^4)).card := by
  classical
  have Mpos : 0<M := by omega
  have cap : indexBlock P M d a b ⊆ (Icc 1 (upperFactor P)).biUnion
      (fun z => valueBlock P M d a b (z*M^4)) := by
    intro n hn
    obtain ⟨hlo,hhi⟩ := (mem_filter.mp hn).2
    obtain ⟨lo,hi⟩ := polynomial_window P degree lead large hlo hhi.le
    let m := (2*P.eval (n:ℤ)).toNat
    have bot : (0:ℤ)≤2*P.eval (n:ℤ) := (Int.natCast_nonneg _).trans lo
    have eqm : (m:ℤ)=2*P.eval (n:ℤ) := Int.toNat_of_nonneg bot
    rw [←eqm] at lo hi
    obtain ⟨z,hz,one,two⟩ := value_cover (pow_pos Mpos 4)
      (show M^4 ≤ m by exact_mod_cast lo) (show m≤upperFactor P*M^4 by exact_mod_cast hi)
    refine mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hn,?_⟩⟩
    rw [←eqm]
    exact ⟨by exact_mod_cast one,by exact_mod_cast two⟩
  exact (card_le_card cap).trans (card_biUnion_le ..)


theorem index_block_from_values (P : Polynomial ℤ) (degree : P.natDegree=4) (lead : 0<P.leadingCoeff)
    {M d a b : ℕ} {B : ℝ} (large : 2*lowerHeight P+1 ≤ M)
    (vals : ∀ X : ℕ, M^4≤X → X≤upperFactor P*M^4 →
      ((valueBlock P M d a b X).card:ℝ) ≤ B) :
    ((indexBlock P M d a b).card:ℝ) ≤ (upperFactor P:ℝ)*B := by
  have h := index_le_value_sum P degree lead (d:=d) (a:=a) (b:=b) large
  calc
    _ ≤ ∑ z∈Icc 1 (upperFactor P), ((valueBlock P M d a b (z*M^4)).card:ℝ) := by exact_mod_cast h
    _ ≤ ∑ _z∈Icc 1 (upperFactor P), B := sum_le_sum fun z hz =>
      vals (z*M^4) (by simpa using Nat.mul_le_mul_right (M^4) (mem_Icc.mp hz).1)
        (Nat.mul_le_mul_right (M^4) (mem_Icc.mp hz).2)
    _ = _ := by simp

theorem frozen_from_value_blocks (P : Polynomial ℤ) (degree : P.natDegree=4) (lead : 0<P.leadingCoeff)
    (vals : ∀ k : ℕ, ∀ η : ℝ, 0<η → ∃ C : ℝ, 0<C ∧ ∃ M₀ : ℕ,
      ∀ M : ℕ, M₀≤M → 2≤M → ∀ X : ℕ, M^4≤X → X≤upperFactor P*M^4 →
      ∀ d a b : ℕ, 2≤d → (d:ℝ)≤(1+Real.log M)^k → a<d → b<d → a.Coprime d → b.Coprime d →
      ((valueBlock P M d a b X).card:ℝ) ≤ C*(M:ℝ)^(3/4+η:ℝ)) :
    ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → ∀ d a b : ℕ, 2≤d →
      (d:ℝ)≤(1+Real.log N)^k → a<d → b<d → a.Coprime d → b.Coprime d →
      let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ)
        ((d:ℤ)∣m-(a:ℤ)-(b:ℤ)) ∧ ¬∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
          (p:ℤ)+(q:ℤ)=m ∧ Nat.mod p d=a
      (((Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^(3/4+ε:ℝ) := by
  apply frozen_from_index_blocks
  intro k η hη
  obtain ⟨C,hC,M₀,bound⟩ := vals k η hη
  let K := max M₀ (2*lowerHeight P+1)
  let U := (upperFactor P:ℝ)*C
  have U0 : 0≤U := mul_nonneg (Nat.cast_nonneg _) hC.le
  refine ⟨U+(K:ℝ)+1,by positivity,?_⟩
  intro M hm d a b d1 dm ha hb ac bc
  have m1 : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
  have pw : (1:ℝ) ≤ (M:ℝ)^(3/4+η:ℝ) := Real.one_le_rpow m1 (by linarith)
  by_cases high : K≤M
  · have large := (le_max_right ..).trans high
    have above := (le_max_left ..).trans high
    have row := index_block_from_values P degree lead (d:=d) (a:=a) (b:=b) large
      (fun X xlo xhi => bound M above hm X xlo xhi d a b d1 dm ha hb ac bc)
    apply row.trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp [U]; linarith [Nat.cast_nonneg (α:=ℝ) K])
      (zero_le_one.trans pw)
  · have small : (indexBlock P M d a b).card ≤ M :=
      (card_le_card (show indexBlock P M d a b ⊆ Ico M (2*M) from
        fun _ h => mem_Ico.mpr (mem_filter.mp h).2)).trans (by simp; omega)
    calc
      _ ≤ (K:ℝ) := by exact_mod_cast small.trans (by omega : M≤K)
      _ ≤ U+(K:ℝ)+1 := by linarith
      _ ≤ _ := (le_mul_iff_one_le_right (by positivity)).mpr pw


theorem leanWindowForParent (P : Polynomial ℤ) (degree : P.natDegree = 4) (lead : 0 < P.leadingCoeff) (window : ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ,
  ∀ M : ℕ, M₀ ≤ M → 2 ≤ M → ∀ X : ℕ, M ^ 4 ≤ X →
  X ≤ (16 * (2 * P.leadingCoeff.natAbs + 1)) * M ^ 4 →
  ∀ d a b : ℕ, 2 ≤ d → (d : ℝ) ≤ (1 + Real.log M) ^ k →
  a < d → b < d → a.Coprime d → b.Coprime d →
  let localBad := fun n : ℕ =>
    let m : ℤ := 2 * P.eval (n : ℤ)
    (X : ℤ) < 2 * m ∧ m ≤ (X : ℤ) ∧ (d : ℤ) ∣ m - a - b ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a
  ∀ [DecidablePred localBad],
    (((Finset.Ico M (2 * M)).filter localBad).card : ℝ) ≤ C * (M : ℝ) ^ (3/4 + η)
) : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ d a b : ℕ, 2 ≤ d → (d : ℝ) ≤ (1 + Real.log N) ^ k →
  a < d → b < d → a.Coprime d → b.Coprime d →
  let bad := fun n : ℕ =>
    let m : ℤ := 2 * P.eval (n : ℤ)
    (d : ℤ) ∣ m - a - b ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a
  ∀ [DecidablePred bad],
    (((Finset.Icc 1 N).filter bad).card : ℝ) ≤ C * (N : ℝ) ^ (3/4 + ε)
 := by
  classical
  have localBound : ∀ k : ℕ, ∀ η : ℝ, 0<η → ∃ C : ℝ, 0<C ∧ ∃ M₀ : ℕ,
      ∀ M : ℕ, M₀≤M → 2≤M → ∀ X : ℕ, M^4≤X → X≤upperFactor P*M^4 →
      ∀ d a b : ℕ, 2≤d → (d:ℝ)≤(1+Real.log M)^k → a<d → b<d → a.Coprime d → b.Coprime d →
      ((valueBlock P M d a b X).card:ℝ) ≤ C*(M:ℝ)^(3/4+η:ℝ) := by
    intro k η pos
    obtain ⟨C, cp, M₀, row⟩ := window k η pos
    refine ⟨C, cp, M₀, ?_⟩
    intro M big m2 X xlo xhi d a b d2 dm ha hb ac bc
    let pred (n : ℕ) := let m : ℤ := 2 * P.eval (n : ℤ)
      (X : ℤ) < 2*m ∧ m ≤ (X : ℤ) ∧ (d : ℤ) ∣ m - a - b ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a
    have est : (((Ico M (2*M)).filter pred).card : ℝ) ≤ C*(M:ℝ)^(3/4+η:ℝ) :=
      row M big m2 X xlo xhi d a b d2 dm ha hb ac bc
    refine le_trans ?_ est
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    simp only [valueBlock, indexBlock, badIndices, mem_filter, mem_Icc, mem_Ico] at hn ⊢
    obtain ⟨⟨⟨_, compat, miss⟩, lo, hi⟩, vlo, vhi⟩ := hn
    exact ⟨⟨lo,hi⟩,vlo,vhi,compat,miss⟩
  intro k ε he
  obtain ⟨C, cp, full⟩ := frozen_from_value_blocks P degree lead localBound k ε he
  refine ⟨C, cp, ?_⟩
  intro N n2 d a b d2 dm ha hb ac bc
  dsimp only
  intro dec
  have est := full N n2 d a b d2 dm ha hb ac bc
  refine le_trans (le_of_eq ?_) est
  apply congrArg (fun t : Finset ℕ => (t.card : ℝ))
  ext n
  simp only [Finset.mem_filter]
  rfl

end
end WeycherSingleBlock

namespace WeycherSingleBlock
noncomputable section
theorem compactWindowForParent : ∀ (P : Polynomial ℤ), P.natDegree = 4 → 0 < P.leadingCoeff →
  let tgt := fun n : ℕ => 2 * P.eval (n : ℤ)
  let bad := fun (d a b n : ℕ) => (d : ℤ) ∣ tgt n - a - b ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = tgt n ∧ p % d = a
  let adm := fun (k M d a b : ℕ) => 2 ≤ d ∧ (d : ℝ) ≤ (1 + Real.log M) ^ k ∧
    a < d ∧ b < d ∧ a.Coprime d ∧ b.Coprime d
  let cost := fun (t : Finset ℕ) (d a b : ℕ) (v : ℝ) =>
    ∀ [DecidablePred (bad d a b)], ((t.filter (bad d a b)).card : ℝ) ≤ v
  let win := fun (M X : ℕ) => (Finset.Ico M (2*M)).filter fun n =>
    (X : ℤ) < 2 * tgt n ∧ tgt n ≤ X
  let U := 16 * (2 * P.leadingCoeff.natAbs + 1)
  let size := fun (C : ℝ) (N : ℕ) (e : ℝ) => C * (N : ℝ) ^ (3/4 + e)
  (∀ (k : ℕ) (η : ℝ), 0 < η → ∃ C : ℝ, ∃ L : ℕ, 0 < C ∧
    ∀ M X d a b : ℕ, (L ≤ M ∧ 2 ≤ M ∧ M^4 ≤ X ∧ X ≤ U*M^4 ∧ adm k M d a b) →
    cost (win M X) d a b (size C M η)) →
  ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ N d a b : ℕ, (2 ≤ N ∧ adm k N d a b) →
    cost (Finset.Icc 1 N) d a b (size C N ε) := by
  have h : ∀ (P : Polynomial ℤ), P.natDegree = 4 → 0 < P.leadingCoeff → (∀ (k : ℕ) (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ,
  ∀ M : ℕ, M₀ ≤ M → 2 ≤ M → ∀ X : ℕ, M ^ 4 ≤ X →
  X ≤ (16 * (2 * P.leadingCoeff.natAbs + 1)) * M ^ 4 →
  ∀ d a b : ℕ, 2 ≤ d → (d : ℝ) ≤ (1 + Real.log M) ^ k →
  a < d → b < d → a.Coprime d → b.Coprime d →
  let localBad := fun n : ℕ =>
    let m : ℤ := 2 * P.eval (n : ℤ)
    (X : ℤ) < 2 * m ∧ m ≤ (X : ℤ) ∧ (d : ℤ) ∣ m - a - b ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a
  ∀ [DecidablePred localBad],
    (((Finset.Ico M (2 * M)).filter localBad).card : ℝ) ≤ C * (M : ℝ) ^ (3/4 + η)
) → (∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ d a b : ℕ, 2 ≤ d → (d : ℝ) ≤ (1 + Real.log N) ^ k →
  a < d → b < d → a.Coprime d → b.Coprime d →
  let bad := fun n : ℕ =>
    let m : ℤ := 2 * P.eval (n : ℤ)
    (d : ℤ) ∣ m - a - b ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a
  ∀ [DecidablePred bad],
    (((Finset.Icc 1 N).filter bad).card : ℝ) ≤ C * (N : ℝ) ^ (3/4 + ε)
) := leanWindowForParent
  classical
  intro P degree lead
  dsimp only
  intro hw k e he
  have winOld : ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ,
  ∀ M : ℕ, M₀ ≤ M → 2 ≤ M → ∀ X : ℕ, M ^ 4 ≤ X →
  X ≤ (16 * (2 * P.leadingCoeff.natAbs + 1)) * M ^ 4 →
  ∀ d a b : ℕ, 2 ≤ d → (d : ℝ) ≤ (1 + Real.log M) ^ k →
  a < d → b < d → a.Coprime d → b.Coprime d →
  let localBad := fun n : ℕ =>
    let m : ℤ := 2 * P.eval (n : ℤ)
    (X : ℤ) < 2 * m ∧ m ≤ (X : ℤ) ∧ (d : ℤ) ∣ m - a - b ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a
  ∀ [DecidablePred localBad],
    (((Finset.Ico M (2 * M)).filter localBad).card : ℝ) ≤ C * (M : ℝ) ^ (3/4 + η)
 := by
    intro k η he
    obtain ⟨C,L,c0,row⟩ := hw k η he
    refine ⟨C,c0,L,?_⟩
    intro M lm m2 X xlo xhi d a b d2 dm ha hb ac bc
    dsimp only
    intro dec
    apply le_trans _ (row M X d a b ⟨lm,m2,xlo,xhi,d2,dm,ha,hb,ac,bc⟩)
    apply le_of_eq
    apply congrArg (fun t : Finset ℕ => (t.card : ℝ))
    ext n
    simp only [Finset.mem_filter, and_assoc]
  obtain ⟨C,cp,global⟩ := h P degree lead winOld k e he
  refine ⟨C,cp,?_⟩
  rintro N d a b ⟨n2,d2,dm,ha,hb,ac,bc⟩
  intro dec
  exact global N n2 d a b d2 dm ha hb ac bc

end
end WeycherSingleBlock

theorem Conjectures.Cuts.Task9770a6a60ea810915419313b : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       have x4 : ℕ → ℤ := fun (x4 : ℕ) => (2 : ℤ) * Polynomial.eval (↑x4) x1;       have x5 : ℕ → ℕ → ℕ → ℕ → Prop := fun (x5 x6 x7 x8 : ℕ) => ↑x5 ∣ x4 x8 - ↑x6 - ↑x7 ∧ ¬∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧ ↑x9 + ↑x10 = x4 x8 ∧ x9 % x5 = x6;       have x6 : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun (x6 x7 x8 x9 x10 : ℕ) => (2 : ℕ) ≤ x8 ∧ ↑x8 ≤ ((1 : ℝ) + Real.log ↑x7) ^ x6 ∧ x9 < x8 ∧ x10 < x8 ∧ x9.Coprime x8 ∧ x10.Coprime x8;       have x7 : Finset ℕ → ℕ → ℕ → ℕ → ℝ → Prop := fun (x7 : Finset ℕ) (x8 x9 x10 : ℕ) (x11 : ℝ) => ∀ [x12 : DecidablePred (x5 x8 x9 x10)], ↑(Finset.filter (x5 x8 x9 x10) x7).card ≤ x11;       have x8 : ℕ → ℕ → Finset ℕ := fun (x8 x9 : ℕ) => {x10 ∈ Finset.Ico x8 ((2 : ℕ) * x8) | ↑x9 < (2 : ℤ) * x4 x10 ∧ x4 x10 ≤ ↑x9};       have x9 : ℕ := (16 : ℕ) * ((2 : ℕ) * x1.leadingCoeff.natAbs + (1 : ℕ));       have x10 : ℝ → ℕ → ℝ → ℝ := fun (x10 : ℝ) (x11 : ℕ) (x12 : ℝ) => x10 * ↑x11 ^ ((3 / 4 : ℝ) + x12);       (∀ (x11 : ℕ) (x12 : ℝ), (0 : ℝ) < x12 → ∃ (x14 : ℝ) (x15 : ℕ), (0 : ℝ) < x14 ∧ ∀ (x16 x17 x18 x19 x20 : ℕ), x15 ≤ x16 ∧ (2 : ℕ) ≤ x16 ∧ x16 ^ (4 : ℕ) ≤ x17 ∧ x17 ≤ x9 * x16 ^ (4 : ℕ) ∧ x6 x11 x16 x18 x19 x20 → x7 (x8 x16 x17) x18 x19 x20 (x10 x14 x16 x12)) → ∀ (x12 : ℕ) (x13 : ℝ), (0 : ℝ) < x13 → ∃ (x15 : ℝ), (0 : ℝ) < x15 ∧ ∀ (x16 x17 x18 x19 : ℕ), (2 : ℕ) ≤ x16 ∧ x6 x12 x16 x17 x18 x19 → x7 (Finset.Icc (1 : ℕ) x16) x17 x18 x19 (x10 x15 x16 x13)) := by
  exact WeycherSingleBlock.compactWindowForParent
