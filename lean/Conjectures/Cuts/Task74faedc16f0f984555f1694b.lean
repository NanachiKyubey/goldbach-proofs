import Mathlib
import Conjectures.Cuts.Task15427979739773da697a0459
import Conjectures.Goldbach.BinaryShiftExceptionUnion
import Conjectures.Goldbach.ContinuousParseval


-- Bernoulli distribution helpers from public TwoOrbitFullDetector.
open Finset
namespace TwoOrbitPerturb

def probWU {α : Type*} [DecidableEq α] (p : α → ℝ) (U S : Finset α) : ℝ :=
  (∏ i ∈ S, p i) * (∏ i ∈ U \ S, (1 - p i))

lemma probWU_nonneg {α : Type*} [DecidableEq α] (p : α → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (U S : Finset α) : 0 ≤ probWU p U S := by
  unfold probWU
  exact mul_nonneg (Finset.prod_nonneg fun i _ => hp0 i) (Finset.prod_nonneg fun i _ => by linarith [hp1 i])

/-- Master factorization identity: `∑_{S ⊆ U} probWU p U S * (∏_{i ∈ S} f₁ i) * (∏_{i ∈ U \ S} f₀ i) = ∏_{i ∈ U} (p i * f₁ i + (1 - p i) * f₀ i)`. -/
lemma sum_probWU_prod {α : Type*} [DecidableEq α] (p f₁ f₀ : α → ℝ) (U : Finset α) :
    ∑ S ∈ U.powerset, probWU p U S * (∏ i ∈ S, f₁ i) * (∏ i ∈ U \ S, f₀ i) =
      ∏ i ∈ U, (p i * f₁ i + (1 - p i) * f₀ i) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold probWU
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

lemma sum_probWU_eq_one {α : Type*} [DecidableEq α] (p : α → ℝ) (U : Finset α) :
    ∑ S ∈ U.powerset, probWU p U S = 1 := by
  have h := sum_probWU_prod p (fun _ => 1) (fun _ => 1) U
  simpa using h

/-- Splitting `U = A ⊔ B` factors `probWU p U (S₁ ∪ S₂) = probWU p A S₁ * probWU p B S₂`. -/
lemma probWU_union_disjoint {α : Type*} [DecidableEq α] (p : α → ℝ) {A B S₁ S₂ : Finset α}
    (hAB : Disjoint A B) (hS₁ : S₁ ⊆ A) (hS₂ : S₂ ⊆ B) :
    probWU p (A ∪ B) (S₁ ∪ S₂) = probWU p A S₁ * probWU p B S₂ := by
  have hSdisj : Disjoint S₁ S₂ := Disjoint.mono hS₁ hS₂ hAB
  have hdiff : (A ∪ B) \ (S₁ ∪ S₂) = (A \ S₁) ∪ (B \ S₂) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxA | hxB, hnot⟩
      · exact Or.inl ⟨hxA, fun h => hnot (Or.inl h)⟩
      · exact Or.inr ⟨hxB, fun h => hnot (Or.inr h)⟩
    · rintro (⟨hxA, hnot1⟩ | ⟨hxB, hnot2⟩)
      · refine ⟨Or.inl hxA, ?_⟩
        rintro (h1 | h2)
        · exact hnot1 h1
        · exact Finset.disjoint_left.mp hAB hxA (hS₂ h2)
      · refine ⟨Or.inr hxB, ?_⟩
        rintro (h1 | h2)
        · exact Finset.disjoint_right.mp hAB hxB (hS₁ h1)
        · exact hnot2 h2
  have hDdisj : Disjoint (A \ S₁) (B \ S₂) := Disjoint.mono sdiff_subset sdiff_subset hAB
  unfold probWU
  rw [Finset.prod_union hSdisj, hdiff, Finset.prod_union hDdisj]
  ring

end TwoOrbitPerturb
open TwoOrbitPerturb



open Finset Filter


private theorem sparseRadixTrunc : (∀ (b k n : ℕ), 2 ≤ b → (∑ i : Fin k, ((n/b^(i:ℕ)) % b)*b^(i:ℕ)) = n % b^k) := by
  intro b k n hb
  have tel (j : ℕ) : (∑ i : Fin j, ((n/b^(i:ℕ)) % b)*b^(i:ℕ)) + (n/b^j)*b^j = n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
      rw [← Nat.div_div_eq_div_mul]
      have hd := congrArg (fun z : ℕ => z*b^j) (Nat.mod_add_div (n/b^j) b)
      nlinarith only [ih,hd]
  have ht := tel k
  have hm := Nat.mod_add_div n (b^k)
  rw [Nat.mul_comm (b^k)] at hm
  omega


private theorem sparseRadixWord : (∀ (b k : ℕ), 2 ≤ b → ∀ w : Fin k → ℕ, (∀ i, w i < b) →
    let n := ∑ i : Fin k, w i*b^(i:ℕ)
    n < b^k ∧ ∀ i : Fin k, (n/b^(i:ℕ)) % b = w i) := by
  intro b k hb
  induction k with
  | zero =>
    intro w _
    simp
  | succ k ih =>
    intro w hw
    let a := ∑ i : Fin k, w i.succ * b^(i:ℕ)
    have htail := ih (fun i => w i.succ) (fun i => hw i.succ)
    change a < b^k ∧ ∀ i : Fin k, (a/b^(i:ℕ)) % b = w i.succ at htail
    have splitSum : (∑ i : Fin (k+1), w i*b^(i:ℕ)) = w 0 + b*a := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      dsimp only [a]
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)
    dsimp only
    rw [splitSum]
    have h0 := hw 0
    have hpos : 0 < b := by omega
    have hdiv : (w 0 + b*a)/b = a := by simp [Nat.add_mul_div_left, hpos, Nat.div_eq_of_lt h0]
    constructor
    · rw [pow_succ']
      calc
        w 0+b*a < b+b*a := Nat.add_lt_add_right h0 _
        _ = b*(a+1) := by ring
        _ ≤ b*b^k := Nat.mul_le_mul_left _ htail.1
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Nat.add_mod, Nat.mod_eq_of_lt h0]
      · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
        exact htail.2 j

def digitalWord (b : ℕ) (A : Finset ℕ) : ℕ := ∑ i ∈ A, b^i

private theorem digitalWordDecode {b k : ℕ} (hb : 2 ≤ b) {A : Finset ℕ} (hA : A ⊆ range k) :
    digitalWord b A < b^k ∧ ∀ i : Fin k,
      digitalWord b A / b^(i:ℕ) % b = if (i:ℕ) ∈ A then 1 else 0 := by
  have code : (∑ i : Fin k, (if (i:ℕ) ∈ A then 1 else 0)*b^(i:ℕ)) = digitalWord b A := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (if i ∈ A then 1 else 0)*b^i)]
    simp only [ite_mul,one_mul,zero_mul,← sum_filter]
    have e : (range k).filter (fun i => i ∈ A) = A := by
      ext i
      simp only [mem_filter]
      exact ⟨And.right,fun h => ⟨hA h,h⟩⟩
    rw [e]
    rfl
  have w := sparseRadixWord b k hb (fun i => if (i:ℕ) ∈ A then 1 else 0)
    (fun i => by split <;> omega)
  change (∑ i : Fin k, (if (i:ℕ) ∈ A then 1 else 0)*b^(i:ℕ)) < _ ∧ _ at w
  simpa only [code] using w

private theorem digitalWordInject {b k : ℕ} (hb : 2 ≤ b) {A B : Finset ℕ}
    (hA : A ⊆ range k) (hB : B ⊆ range k) (eq : digitalWord b A = digitalWord b B) :
    A = B := by
  ext i
  constructor
  · intro hi
    have ilt := mem_range.mp (hA hi)
    have ea := (digitalWordDecode hb hA).2 ⟨i,ilt⟩
    have eb := (digitalWordDecode hb hB).2 ⟨i,ilt⟩
    rw [eq,eb] at ea
    by_contra! no
    simp [no,hi] at ea
  · intro hi
    have ilt := mem_range.mp (hB hi)
    have ea := (digitalWordDecode hb hA).2 ⟨i,ilt⟩
    have eb := (digitalWordDecode hb hB).2 ⟨i,ilt⟩
    rw [← eq,ea] at eb
    by_contra! no
    simp [no,hi] at eb

private theorem digitalAtom {θ : ℝ} (hθ₁ : 1/4 ≤ θ) (hθ₂ : θ ≤ 3/4)
    (U A : Finset ℕ) (hs : A ⊆ U) :
    probWU (fun _ => θ) U A ≤ (3/4:ℝ)^U.card := by
  have zero : 0 ≤ θ := by linarith
  have zero' : 0 ≤ 1-θ := by linarith
  have exp : (U\A).card+A.card=U.card := card_sdiff_add_card_eq_card hs
  rw [probWU,prod_const,prod_const,← exp, pow_add,mul_comm ((3/4:ℝ)^((U\A).card))]
  exact mul_le_mul (pow_le_pow_left₀ zero hθ₂ _) (pow_le_pow_left₀ zero' (by linarith) _)
    (pow_nonneg zero' _) (by positivity)

theorem digitalWordResidueMass {b k ℓ q m r : ℕ} (hb : 2 ≤ b) (hlk : ℓ ≤ k)
    (hm : 0 < m) (hbound : m*b^ℓ ≤ q) (θ : ℝ) (hθ₁ : 1/4 ≤ θ) (hθ₂ : θ ≤ 3/4) :
    (∑ A ∈ (range k).powerset with Nat.ModEq q (m*digitalWord b A) r,
      probWU (fun _ => θ) (range k) A) ≤ (3/4:ℝ)^ℓ := by
  classical
  let H := Ico ℓ k
  let L := range ℓ
  let U := range k
  let p := fun _ : ℕ => θ
  have hui : H∪L = U := by
    ext i
    simp only [H,L,U,mem_union,mem_Ico,mem_range]
    omega
  have hd : Disjoint H L := by
    rw [disjoint_left]
    intro i iH iL
    exact (not_lt_of_ge (mem_Ico.mp iH).1) (mem_range.mp iL)
  have theta0 : 0 ≤ θ := by linarith
  have theta1 : θ ≤ 1 := by linarith
  have nonneg (S A : Finset ℕ) : 0 ≤ probWU p S A :=
    probWU_nonneg p (fun _ => theta0) (fun _ => theta1) _ _
  have hsum (A : Finset ℕ) (a : A ∈ H.powerset) :
      (∑ B ∈ L.powerset with Nat.ModEq q (m*(digitalWord b A+digitalWord b B)) r,
        probWU p H A*probWU p L B) ≤ probWU p H A*(3/4:ℝ)^ℓ := by
    let V := L.powerset.filter (fun B => Nat.ModEq q (m*(digitalWord b A+digitalWord b B)) r)
    have short (B : Finset ℕ) (hB : B ∈ V) : m*digitalWord b B < q := by
      have hB' : B ⊆ range ℓ := mem_powerset.mp (mem_filter.mp hB).1
      exact (Nat.mul_lt_mul_of_pos_left (digitalWordDecode hb hB').1 hm).trans_le hbound
    have card : V.card ≤ 1 := by
      apply card_le_one.mpr
      intro B hB C hC
      have a := (mem_filter.mp hB).2
      have c := (mem_filter.mp hC).2
      rw [Nat.mul_add] at a c
      have hd := Nat.ModEq.add_left_cancel (Nat.ModEq.refl (n := q) (m*digitalWord b A))
        (a.trans c.symm)
      change (m*digitalWord b B)%q=(m*digitalWord b C)%q at hd
      rw [Nat.mod_eq_of_lt (short B hB),Nat.mod_eq_of_lt (short C hC)] at hd
      exact digitalWordInject hb (mem_powerset.mp (mem_filter.mp hB).1)
        (mem_powerset.mp (mem_filter.mp hC).1) (Nat.eq_of_mul_eq_mul_left hm hd)
    calc
      _ ≤ ∑ _ ∈ V, probWU p H A*(3/4:ℝ)^ℓ := by
        apply sum_le_sum
        intro B hB
        apply mul_le_mul_of_nonneg_left _ (nonneg H A)
        simpa only [L,card_range] using digitalAtom hθ₁ hθ₂ L B (mem_powerset.mp (mem_filter.mp hB).1)
      _ = (V.card:ℝ)*(probWU p H A*(3/4:ℝ)^ℓ) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        have hC : (V.card:ℝ) ≤ 1 := by exact_mod_cast card
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (mul_nonneg (nonneg H A) (by positivity))
  let T := (H.powerset).product (L.powerset)
  have recover {A B : Finset ℕ} (ha : A ⊆ H) (hb' : B ⊆ L) :
      (A∪B)∩H=A ∧ (A∪B)∩L=B := by
    constructor
    · ext i
      simp only [mem_inter,mem_union]
      refine ⟨?_,fun h => ⟨Or.inl h,ha h⟩⟩
      rintro ⟨h|h,hH⟩
      · exact h
      · exact ((disjoint_left.mp hd) hH (hb' h)).elim
    · ext i
      simp only [mem_inter,mem_union]
      refine ⟨?_,fun h => ⟨Or.inr h,hb' h⟩⟩
      rintro ⟨h|h,hL⟩
      · exact ((disjoint_left.mp hd) (ha h) hL).elim
      · exact h
  have splitWeight :
      (∑ A ∈ U.powerset,
        if Nat.ModEq q (m*digitalWord b A) r then probWU p U A else 0)
       = ∑ a ∈ T, if Nat.ModEq q (m*(digitalWord b a.1+digitalWord b a.2)) r
          then probWU p H a.1*probWU p L a.2 else 0 := by
    symm
    apply sum_bij (fun a _ => a.1∪a.2)
    · intro a ha
      obtain ⟨hA,hB⟩ := mem_product.mp ha
      rw [mem_powerset,← hui]
      intro j hj
      rcases mem_union.mp hj with h|h
      · exact mem_union_left _ (mem_powerset.mp hA h)
      · exact mem_union_right _ (mem_powerset.mp hB h)
    · intro a ha c hc eq
      obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha
      obtain ⟨hc₁,hc₂⟩ := mem_product.mp hc
      have aa := recover (mem_powerset.mp ha₁) (mem_powerset.mp ha₂)
      have cc := recover (mem_powerset.mp hc₁) (mem_powerset.mp hc₂)
      rw [eq] at aa
      exact Prod.ext (aa.1.symm.trans cc.1) (aa.2.symm.trans cc.2)
    · intro W hW
      have hWU : W ⊆ U := mem_powerset.mp hW
      refine ⟨(W∩H,W∩L),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powerset.mpr inter_subset_right⟩,?_⟩
      ext i
      simp only [mem_union,mem_inter]
      constructor
      · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
      · intro h
        have j : i ∈ H∪L := by rw [hui]; exact hWU h
        exact (mem_union.mp j).elim (fun v => Or.inl ⟨h,v⟩) (fun v => Or.inr ⟨h,v⟩)
    · intro a ha
      obtain ⟨hA,hB⟩ := mem_product.mp ha
      have hdab : Disjoint a.1 a.2 :=
        hd.mono (mem_powerset.mp hA) (mem_powerset.mp hB)
      have eq : digitalWord b (a.1∪a.2) = digitalWord b a.1+digitalWord b a.2 := sum_union hdab
      rw [eq,← hui,probWU_union_disjoint p hd (mem_powerset.mp hA) (mem_powerset.mp hB)]
  change (∑ A ∈ U.powerset with Nat.ModEq q (m*digitalWord b A) r, probWU p U A) ≤ _
  rw [sum_filter,splitWeight]
  unfold T
  rw [show H.powerset.product L.powerset = H.powerset ×ˢ L.powerset by rfl, Finset.sum_product]
  simp only [← sum_filter]
  calc
    _ ≤ ∑ A ∈ H.powerset, probWU p H A*(3/4:ℝ)^ℓ := sum_le_sum hsum
    _ = _ := by rw [← sum_mul,sum_probWU_eq_one,one_mul]



open Finset MeasureTheory

theorem digitalDilationIntegral (b : ℕ) (hb : 0 < b) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hp : Function.Periodic g 1) :
    (∫ t in (0:ℝ)..1, f t * g ((b:ℝ)*t)) =
      (b:ℝ)⁻¹ * ∫ u in (0:ℝ)..1,
        (∑ i ∈ range b, f ((u+i)/(b:ℝ))) * g u := by
  have bp : (0:ℝ) < b := Nat.cast_pos.mpr hb
  let F (t : ℝ) := f t*g ((b:ℝ)*t)
  let cell (i : ℕ) := (i:ℝ)/(b:ℝ)
  let J (i : ℕ) (u : ℝ) := f ((u+i)/(b:ℝ))*g u
  have hF : Continuous F := hf.mul (hg.comp (by fun_prop))
  have hJ (i : ℕ) : Continuous (J i) := (hf.comp (by fun_prop)).mul hg
  have cells : (∫ t in (0:ℝ)..1, F t) =
      ∑ i ∈ range b, ∫ t in cell i..cell (i+1), F t := by
    symm
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (μ := MeasureTheory.volume) (a := cell) (n := b) (fun k _ => hF.intervalIntegrable _ _)
    simpa [cell,bp.ne'] using h
  have one (i : ℕ) : (∫ t in cell i..cell (i+1), F t) =
      (b:ℝ)⁻¹*(∫ u in (0:ℝ)..1, J i u) := by
    have eval (t : ℝ) : F t = J i ((b:ℝ)*t-i) := by
      have arg : (((b:ℝ)*t-i)+i)/(b:ℝ) = t := by field_simp <;> ring
      have per : g ((b:ℝ)*t-i) = g ((b:ℝ)*t) := by
        have e := hp.nat_mul i ((b:ℝ)*t-i)
        simpa using e.symm
      dsimp [F,J]
      rw [arg,per]
    simp_rw [eval]
    rw [intervalIntegral.integral_comp_mul_sub (J i) bp.ne']
    have left : (b:ℝ)*cell i-i=0 := by dsimp [cell]; field_simp <;> ring
    have right : (b:ℝ)*cell (i+1)-i=1 := by dsimp [cell]; push_cast; field_simp; ring
    rw [left,right,smul_eq_mul]
  have interchange (S : Finset ℕ) :
      (∑ i ∈ S, ∫ u in (0:ℝ)..1, J i u) =
        ∫ u in (0:ℝ)..1, ∑ i ∈ S,J i u := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      simp only [sum_insert hi,ih]
      symm
      exact intervalIntegral.integral_add (hJ i |>.intervalIntegrable _ _)
        (by
          have c : Continuous (fun x => ∑ j ∈ S, J j x) :=
            continuous_finsetSum _ (fun j _ => hJ j)
          exact c.intervalIntegrable _ _)
  change (∫ t in (0:ℝ)..1,F t) = _
  rw [cells]
  simp_rw [one,← mul_sum,interchange]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  exact (sum_mul _ _ _).symm

theorem digitalMinorThresholdProd (a u z r : ℝ) (ha : 0 ≤ a) (hau : a ≤ u)
    (hz : 0 ≤ z) (hr : 0 < r) (m : ℕ) :
    a^2*z ≤ r*a^2 + u^2*(z^(m+1)/r^m) := by
  have hzpos : 0 ≤ z^(m+1)/r^m := div_nonneg (pow_nonneg hz _) (pow_nonneg hr.le _)
  by_cases hs : z ≤ r
  · calc
      _ ≤ r*a^2 := by nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg a)]
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (sq_nonneg u) hzpos)
  · have hzr : r ≤ z := le_of_not_ge hs
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hzr m) hz
    have div : z ≤ z^(m+1)/r^m := (le_div_iff₀ (pow_pos hr _)).mpr (by rw [pow_succ]; nlinarith only [h])
    have h₁ := mul_le_mul_of_nonneg_left div (sq_nonneg a)
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hau 2) hzpos
    exact (h₁.trans h₂).trans (le_add_of_nonneg_left (mul_nonneg hr.le (sq_nonneg a)))

noncomputable def digitalProductKernel (b : ℕ) (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, t => g t * digitalProductKernel b g k ((b:ℝ)*t)

theorem digitalProductKernel_continuous (b : ℕ) {g : ℝ → ℝ} (h : Continuous g) :
    ∀ k : ℕ, Continuous (digitalProductKernel b g k) := by
  intro k
  induction k with
  | zero => exact continuous_const
  | succ k hk => exact h.mul (hk.comp (by fun_prop))

theorem digitalProductKernel_periodic (b : ℕ) {g : ℝ → ℝ} (h : Function.Periodic g 1) :
    ∀ k : ℕ, Function.Periodic (digitalProductKernel b g k) 1 := by
  intro k
  induction k with
  | zero => intro t; rfl
  | succ k hk =>
    intro t
    simp only [digitalProductKernel]
    rw [h t, mul_add]
    exact congrArg (g t*·) (by simpa using hk.nat_mul b ((b:ℝ)*t))

theorem digitalProductKernel_nonneg (b : ℕ) {g : ℝ → ℝ} (h : ∀ t, 0 ≤ g t) :
    ∀ k t, 0 ≤ digitalProductKernel b g k t := by
  intro k
  induction k with
  | zero => intro t; simp [digitalProductKernel]
  | succ k hk => intro t; exact mul_nonneg (h t) (hk _)

theorem digitalProductKernel_integral_bound (b : ℕ) (hb : 0 < b)
    {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g 1) (hn : ∀ t, 0 ≤ g t)
    (c : ℝ) (hc : 0 ≤ c)
    (hgrid : ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i ∈ range b,g ((t+i)/(b:ℝ))) ≤ (b:ℝ)*c) :
    ∀ k, (∫ t in (0:ℝ)..1,digitalProductKernel b g k t) ≤ c^k := by
  have bh : (0:ℝ) < b := Nat.cast_pos.mpr hb
  intro k
  induction k with
  | zero => simp [digitalProductKernel]
  | succ k hk =>
    let G := digitalProductKernel b g k
    have contG : Continuous G := digitalProductKernel_continuous b hg k
    have contGrid : Continuous (fun u => ∑ i ∈ range b,g ((u+i)/(b:ℝ))) :=
      continuous_finsetSum _ (fun i _ => hg.comp (by fun_prop))
    change (∫ t in (0:ℝ)..1, g t*G ((b:ℝ)*t)) ≤ c^(k+1)
    rw [digitalDilationIntegral b hb g G hg contG (digitalProductKernel_periodic b hp k)]
    have hbnd :
        (∫ u in (0:ℝ)..1,(∑ i ∈ range b,g ((u+i)/(b:ℝ)))*G u) ≤
        ∫ u in (0:ℝ)..1,((b:ℝ)*c)*G u := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((contGrid.mul contG).intervalIntegrable _ _)
        ((continuous_const.mul contG).intervalIntegrable _ _)
      intro u hu
      exact mul_le_mul_of_nonneg_right (hgrid u hu) (digitalProductKernel_nonneg b hn k u)
    calc
      _ ≤ (b:ℝ)⁻¹*(∫ u in (0:ℝ)..1,((b:ℝ)*c)*G u) :=
        mul_le_mul_of_nonneg_left hbnd (inv_nonneg.mpr bh.le)
      _ = c*(∫ u in (0:ℝ)..1,G u) := by
        rw [intervalIntegral.integral_const_mul,← mul_assoc,← mul_assoc, inv_mul_cancel₀ bh.ne',one_mul]
      _ ≤ c*c^k := mul_le_mul_of_nonneg_left hk hc
      _ = _ := by rw [pow_succ,mul_comm]



open Finset Filter

noncomputable def digitalPhase (t : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)

noncomputable def digitalBernoulliPhase (θ t : ℝ) : ℂ :=
  (1-(θ:ℂ))+(θ:ℂ)*digitalPhase t

theorem digitalBernoulliNormSq (θ t : ℝ) :
    ‖digitalBernoulliPhase θ t‖^2 = 1-2*θ*(1-θ)*(1-Real.cos (2*Real.pi*t)) := by
  have re : (digitalPhase t).re = Real.cos (2*Real.pi*t) := by
    simp [digitalPhase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  have im : (digitalPhase t).im = Real.sin (2*Real.pi*t) := by
    simp [digitalPhase,Complex.exp_im,Complex.mul_re,Complex.mul_im]
  have rwR : (digitalBernoulliPhase θ t).re = (1-θ)+θ*Real.cos (2*Real.pi*t) := by
    simp [digitalBernoulliPhase,Complex.mul_re,re]
  have rwI : (digitalBernoulliPhase θ t).im = θ*Real.sin (2*Real.pi*t) := by
    simp [digitalBernoulliPhase,Complex.mul_im,im]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,rwR,rwI]
  have hf := congrArg (fun x : ℝ => θ^2*x) (Real.sin_sq_add_cos_sq (2*Real.pi*t))
  nlinarith only [hf]

theorem digitalBernoulliNormSqUpper {θ : ℝ} (hθ₁ : 1/4 ≤ θ) (hθ₂ : θ ≤ 3/4) (t : ℝ) :
    ‖digitalBernoulliPhase θ t‖^2 ≤ 1 := by
  rw [digitalBernoulliNormSq]
  have nonneg : 0 ≤ 2*θ*(1-θ)*(1-Real.cos (2*Real.pi*t)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (sub_nonneg.mpr (Real.cos_le_one _))
  linarith

theorem digitalBernoulliAwayNormSq {b : ℕ} (hb : 2 ≤ b) {θ : ℝ}
    (hθ₁ : 1/4 ≤ θ) (hθ₂ : θ ≤ 3/4) {t : ℝ}
    (hlt : 1/(2*(b:ℝ)) ≤ t) (hut : t ≤ 1-1/(2*(b:ℝ))) :
    ‖digitalBernoulliPhase θ t‖^2 ≤ 1-(3/8:ℝ)*(1-Real.cos (Real.pi/(b:ℝ))) := by
  have b0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have bt : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hpi := Real.pi_pos
  have bound (x : ℝ) (hx₁ : 1/(2*(b:ℝ)) ≤ x) (hx₂ : x ≤ 1/2) :
      Real.cos (2*Real.pi*x) ≤ Real.cos (Real.pi/(b:ℝ)) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hx₂ (show 0 ≤ 2*Real.pi by positivity)])
    have identity : (2*Real.pi)*(1/(2*(b:ℝ))) = Real.pi/(b:ℝ) := by field_simp <;> ring
    rw [← identity]
    exact mul_le_mul_of_nonneg_left hx₁ (by positivity)
  have hcos : Real.cos (2*Real.pi*t) ≤ Real.cos (Real.pi/(b:ℝ)) := by
    by_cases half : t ≤ 1/2
    · exact bound t hlt half
    · have hl : 1/(2*(b:ℝ)) ≤ 1-t := by linarith
      have hu : 1-t ≤ 1/2 := by linarith
      have hs := bound (1-t) hl hu
      rw [show 2*Real.pi*(1-t) = 2*Real.pi-2*Real.pi*t by ring,Real.cos_sub] at hs
      simpa using hs
  have mix : (3/8:ℝ) ≤ 2*θ*(1-θ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hθ₁) (sub_nonneg.mpr hθ₂)]
  have diff : 0 ≤ 1-Real.cos (Real.pi/(b:ℝ)) := sub_nonneg.mpr (Real.cos_le_one _)
  have add : (3/8:ℝ)*(1-Real.cos (Real.pi/(b:ℝ))) ≤
      (2*θ*(1-θ))*(1-Real.cos (2*Real.pi*t)) := by
    apply (mul_le_mul_of_nonneg_right mix diff).trans
    apply mul_le_mul_of_nonneg_left (by linarith only [hcos])
    exact (by norm_num : (0:ℝ) ≤ 3/8).trans mix
  rw [digitalBernoulliNormSq]
  linarith

theorem digitalBernoulliGrid {b : ℕ} (hb : 2 ≤ b)
    {θ : ℝ} (hθ₁ : 1/4 ≤ θ) (hθ₂ : θ ≤ 3/4) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (s : ℕ) :
    let ρ := 1-(3/8:ℝ)*(1-Real.cos (Real.pi/(b:ℝ)))
    (∑ i ∈ range b, ‖digitalBernoulliPhase θ ((u+i)/(b:ℝ))‖^(2*s)) ≤
      1+((b:ℝ)-1)*ρ^s := by
  classical
  intro ρ
  have b0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hrho₀ : 0 ≤ ρ := by dsimp [ρ]; linarith [Real.neg_one_le_cos (Real.pi/(b:ℝ))]
  have hrho₁ : ρ ≤ 1 := by dsimp [ρ]; linarith [Real.cos_le_one (Real.pi/(b:ℝ))]
  have hp : ρ^s ≤ 1 := by simpa using (pow_le_pow_left₀ hrho₀ hrho₁ s)
  let t (i : ℕ) := (u+i)/(b:ℝ)
  let bad (i : ℕ) := t i < 1/(2*(b:ℝ)) ∨ 1-1/(2*(b:ℝ)) < t i
  let Bad := (range b).filter bad
  have left (i : ℕ) (h : t i < 1/(2*(b:ℝ))) : i=0 ∧ u<1/2 := by
    dsimp only [t] at h
    have eq : (1:ℝ)/(2*(b:ℝ)) = (1/2)/(b:ℝ) := by ring
    rw [eq,div_lt_div_iff_of_pos_right b0] at h
    have i0 : (i:ℝ) ≥ 0 := Nat.cast_nonneg _
    have ii : (i:ℝ) < 1 := by linarith
    have it : i < 1 := by exact_mod_cast ii
    exact ⟨by omega,by linarith⟩
  have right (i : ℕ) (hi : i < b) (h : 1-1/(2*(b:ℝ)) < t i) : i+1=b ∧ 1/2<u := by
    dsimp only [t] at h
    have eq : 1-1/(2*(b:ℝ)) = ((b:ℝ)-1/2)/(b:ℝ) := by field_simp <;> ring
    rw [eq,div_lt_div_iff_of_pos_right b0] at h
    have B : (i:ℝ)+1 ≤ b := by exact_mod_cast (show i+1≤b by omega)
    have hI : i+1=b := by
      by_contra! ne
      have hh : (i:ℝ)+2 ≤ b := by exact_mod_cast (show i+2 ≤ b by omega)
      linarith
    have B' : (i:ℝ)+1 = b := by exact_mod_cast hI
    exact ⟨hI,by linarith⟩
  have card : Bad.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hI⟩ := mem_filter.mp hi
    obtain ⟨hj,hJ⟩ := mem_filter.mp hj
    rcases hI with hi'|hi' <;> rcases hJ with hj'|hj'
    · rw [(left i hi').1,(left j hj').1]
    · have a := (left i hi').2
      have c := (right j (mem_range.mp hj) hj').2
      linarith
    · have a := (right i (mem_range.mp hi) hi').2
      have c := (left j hj').2
      linarith
    · have a := (right i (mem_range.mp hi) hi').1
      have c := (right j (mem_range.mp hj) hj').1
      omega
  have term (i : ℕ) (hi : i ∈ range b) : ‖digitalBernoulliPhase θ (t i)‖^(2*s) ≤
      ρ^s + (if bad i then 1-ρ^s else 0) := by
    rw [pow_mul]
    by_cases h : bad i
    · simp only [h,ite_true]
      have e := pow_le_pow_left₀ (sq_nonneg _) (digitalBernoulliNormSqUpper hθ₁ hθ₂ (t i)) s
      simpa using e.trans_eq (by ring)
    · change ¬ (t i < 1/(2*(b:ℝ)) ∨ 1-1/(2*(b:ℝ)) < t i) at h
      refine (pow_le_pow_left₀ (sq_nonneg _) (digitalBernoulliAwayNormSq hb hθ₁ hθ₂
        (le_of_not_gt (not_or.mp h).1) (le_of_not_gt (not_or.mp h).2)) s).trans_eq ?_
      simp [show ¬ bad i from h, ρ]
  calc
    _ ≤ ∑ i ∈ range b, (ρ^s+(if bad i then 1-ρ^s else 0)) := sum_le_sum term
    _ = (b:ℝ)*ρ^s + (Bad.card:ℝ)*(1-ρ^s) := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range]
    _ ≤ (b:ℝ)*ρ^s + 1*(1-ρ^s) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (sub_nonneg.mpr hp))
    _ = _ := by ring




open Finset MeasureTheory
open scoped ComplexConjugate
open GoldbachTripleMomentCharacter

noncomputable def digitalWeightedFourier {α : Type*} [Fintype α]
    (a : α → ℤ) (w : α → ℝ) (t : ℝ) : ℂ :=
  ∑ x : α, (w x:ℂ) * E ((a x:ℝ)*t)

theorem digitalWeightedEvenMoment {α : Type*} [Fintype α]
    (a : α → ℤ) (w : α → ℝ) (s : ℕ) :
    let amp := fun (u : Fin s → α) => ∏ i, w (u i)
    let fre := fun (u : Fin s → α) => ∑ i, a (u i)
    let T : Finset ((Fin s → α) × (Fin s → α)) := univ
    (∫ t in (0:ℝ)..1, ‖digitalWeightedFourier a w t‖^(2*s)) =
      ∑ z ∈ T with fre z.1=fre z.2, amp z.1*amp z.2 := by
  classical
  intro amp fre T
  have exp (t : ℝ) : (digitalWeightedFourier a w t)^s =
      ∑ u : Fin s → α, (amp u:ℂ)*E ((fre u:ℝ)*t) := by
    unfold digitalWeightedFourier
    calc
      _ = ∏ _i : Fin s, (∑ x : α, (w x:ℂ)*E ((a x:ℝ)*t)) := by simp
      _ = ∑ u : Fin s → α, ∏ i : Fin s, (w (u i):ℂ)*E ((a (u i):ℝ)*t) :=
        Fintype.prod_sum (fun (_ : Fin s) x => (w x:ℂ)*E ((a x:ℝ)*t))
      _ = _ := by
        apply sum_congr rfl
        intro u _
        rw [prod_mul_distrib]
        dsimp only [amp]
        push_cast
        congr 1
        unfold E
        rw [← Complex.exp_sum]
        congr 1
        dsimp [fre]
        push_cast
        simp only [Finset.sum_mul,Finset.mul_sum]
  let F (z : (Fin s → α) × (Fin s → α)) (t : ℝ) : ℂ :=
    ((amp z.1*amp z.2:ℝ):ℂ) * E (((fre z.1-fre z.2:ℤ):ℝ)*t)
  have expr (t : ℝ) : ((‖digitalWeightedFourier a w t‖^(2*s):ℝ):ℂ) =
      ∑ z ∈ T,F z t := by
    have hh : ((‖digitalWeightedFourier a w t‖^(2*s):ℝ):ℂ) =
      (digitalWeightedFourier a w t)^s*conj ((digitalWeightedFourier a w t)^s) := by
      rw [Complex.mul_conj',norm_pow,show 2*s=s*2 by omega,pow_mul]
      push_cast
      ring
    rw [hh,exp,map_sum,sum_mul]
    have top : T = (univ : Finset (Fin s → α)) ×ˢ (univ : Finset (Fin s → α)) := by simp [T]
    rw [top,sum_product]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    rw [map_mul,Complex.conj_ofReal,eneg]
    dsimp [F]
    push_cast
    rw [show ((fre u:ℝ)-(fre v:ℝ))*t=(fre u:ℝ)*t + -((fre v:ℝ)*t) by ring,phase_add]
    ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [expr]
  rw [intervalIntegral.integral_finsetSum (fun z _ =>
    (show Continuous (F z) by dsimp [F,E]; fun_prop).intervalIntegrable ..)]
  have ortho (z : (Fin s → α) × (Fin s → α)) :
      (∫ t in (0:ℝ)..1, F z t) =
        if fre z.1=fre z.2 then ((amp z.1*amp z.2:ℝ):ℂ) else 0 := by
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, fourier_mode]
    by_cases h : fre z.1 = fre z.2 <;> simp [sub_eq_zero, h]
  simp_rw [ortho,← sum_filter]
  push_cast
  rfl

theorem digitalWeightedMomentMonotone {α : Type*} [Fintype α]
    (a : α → ℤ) (u v : α → ℝ) (h0 : ∀ x, 0 ≤ u x) (hle : ∀ x, u x ≤ v x)
    (s : ℕ) :
    (∫ t in (0:ℝ)..1, ‖digitalWeightedFourier a u t‖^(2*s)) ≤
      ∫ t in (0:ℝ)..1, ‖digitalWeightedFourier a v t‖^(2*s) := by
  classical
  rw [digitalWeightedEvenMoment,digitalWeightedEvenMoment]
  apply sum_le_sum
  intro z _
  apply mul_le_mul
  · exact prod_le_prod₀ (fun i _ => h0 (z.1 i)) (fun i _ => hle (z.1 i))
  · exact prod_le_prod₀ (fun i _ => h0 (z.2 i)) (fun i _ => hle (z.2 i))
  · exact prod_nonneg (fun i _ => h0 (z.2 i))
  · exact prod_nonneg (fun i _ => (h0 (z.1 i)).trans (hle (z.1 i)))



open TwoOrbitPerturb

theorem digitalWeightedFullProduct (b k : ℕ) (θ t : ℝ) :
    digitalWeightedFourier
      (fun A : ↥((range k).powerset) => (digitalWord b A.val:ℤ))
      (fun A => probWU (fun _ => θ) (range k) A.val) t =
      ∏ i ∈ range k, digitalBernoulliPhase θ (((b:ℝ)^i)*t) := by
  classical
  let U := range k
  unfold digitalWeightedFourier
  change (∑ A : ↥(U.powerset), (probWU (fun _ => θ) U (A : Finset ℕ) : ℂ) *
    E (((digitalWord b (A : Finset ℕ) : ℤ) : ℝ) * t)) = _
  rw [Finset.sum_coe_sort U.powerset
    (fun A : Finset ℕ => (probWU (fun _ => θ) U A : ℂ) * E (((digitalWord b A : ℤ) : ℝ) * t))]
  have hterm (i : ℕ) : digitalBernoulliPhase θ ((b:ℝ)^i*t) =
      (θ:ℂ)*E ((b:ℝ)^i*t)+(1-(θ:ℂ))*1 := by
    dsimp [digitalBernoulliPhase,digitalPhase,E]
    ring
  simp_rw [hterm]
  rw [prod_add]
  apply sum_congr rfl
  intro A hA
  rw [prod_mul_distrib,prod_mul_distrib]
  simp only [prod_const_one,mul_one]
  have phase (A : Finset ℕ) : E ((digitalWord b A:ℝ)*t) = ∏ i ∈ A, E ((b:ℝ)^i*t) := by
    unfold E
    rw [← Complex.exp_sum]
    congr 1
    dsimp only [digitalWord]
    push_cast
    simp only [sum_mul,mul_sum]
  push_cast
  rw [phase]
  unfold probWU
  push_cast
  ring

private theorem digitalBernoulliPowerPeriod (θ : ℝ) (s : ℕ) :
    Function.Periodic (fun t => ‖digitalBernoulliPhase θ t‖^(2*s)) 1 := by
  intro t
  have hE : E 1 = 1 := by
    unfold E
    push_cast
    simpa using Complex.exp_two_pi_mul_I
  have prop : digitalPhase (t+1)=digitalPhase t := by
    change E (t+1)=E t
    rw [phase_add,hE,mul_one]
  simp [digitalBernoulliPhase,prop]

private theorem digitalProductNormAt (b k s : ℕ) (θ t : ℝ) :
    ‖∏ i ∈ range k, digitalBernoulliPhase θ ((b:ℝ)^i*t)‖^(2*s) =
      digitalProductKernel b (fun u => ‖digitalBernoulliPhase θ u‖^(2*s)) k t := by
  induction k generalizing t with
  | zero => simp [digitalProductKernel]
  | succ k ih =>
    rw [prod_range_succ']
    simp only [pow_zero,one_mul,norm_mul,mul_pow,digitalProductKernel]
    rw [mul_comm]
    congr 1
    have powarg (i : ℕ) : (b:ℝ)^(i+1)*t = (b:ℝ)^i*((b:ℝ)*t) := by rw [pow_succ,mul_assoc]
    simpa only [powarg] using ih ((b:ℝ)*t)

theorem digitalFullMeasureHighMoment (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ ∀ k (θ : ℝ), 1/4 ≤ θ → θ ≤ 3/4 →
      (∫ t in (0:ℝ)..1,
        ‖digitalWeightedFourier
          (fun A : ↥((range k).powerset) => (digitalWord b A.val:ℤ))
          (fun A => probWU (fun _ => θ) (range k) A.val) t‖^(2*s))
        ≤ (b:ℝ)^((-1+ε)*(k:ℝ)) := by
  have b0 : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  have b1 : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  let ρ := 1-(3/8:ℝ)*(1-Real.cos (Real.pi/(b:ℝ)))
  have ρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith [Real.neg_one_le_cos (Real.pi/(b:ℝ))]
  have ρ1 : ρ < 1 := by
    have hpi := Real.pi_pos
    have hlt : Real.pi/(b:ℝ) ≤ Real.pi := div_le_self hpi.le b1.le
    have h := Real.strictAntiOn_cos
      (show (0:ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl,hpi.le⟩)
      (show Real.pi/(b:ℝ) ∈ Set.Icc 0 Real.pi from ⟨by positivity,hlt⟩)
      (show 0 < Real.pi/(b:ℝ) from by positivity)
    rw [Real.cos_zero] at h
    dsimp [ρ]
    linarith
  have hpos : 0 < ((b:ℝ)^ε-1)/((b:ℝ)-1) := by
    apply div_pos _ (sub_pos.mpr b1)
    exact sub_pos.mpr (Real.one_lt_rpow b1 hε)
  have vt := tendsto_pow_atTop_nhds_zero_of_lt_one ρ0 ρ1
  obtain ⟨S,hS⟩ := eventually_atTop.mp (vt.eventually
    (Iio_mem_nhds hpos))
  let s := max 1 S
  have hs : 0 < s := by dsimp [s]; omega
  have enough : ρ^s ≤ ((b:ℝ)^ε-1)/((b:ℝ)-1) :=
    (hS s (le_max_right _ _)).le
  refine ⟨s,hs,?_⟩
  intro k θ hθ1 hθ2
  have cPos : 0 ≤ (b:ℝ)^(-1+ε) := Real.rpow_nonneg b0.le _
  let g := fun t : ℝ => ‖digitalBernoulliPhase θ t‖^(2*s)
  have gcont : Continuous g := by dsimp [g,digitalBernoulliPhase,digitalPhase]; fun_prop
  have hg : ∀ u ∈ Set.Icc (0:ℝ) 1,
      (∑ i ∈ range b,g ((u+i)/(b:ℝ))) ≤ (b:ℝ)*(b:ℝ)^(-1+ε) := by
    intro u hu
    refine (digitalBernoulliGrid hb hθ1 hθ2 hu.1 hu.2 s).trans ?_
    change 1+((b:ℝ)-1)*ρ^s ≤ (b:ℝ)*(b:ℝ)^(-1+ε)
    rw [show (b : ℝ) * (b : ℝ) ^ (-1 + ε) = (b : ℝ) ^ (1 + (-1 + ε)) by
    calc
      _ = (b : ℝ) ^ (1 : ℝ) * (b : ℝ) ^ (-1 + ε) := by rw [Real.rpow_one]
      _ = _ := (Real.rpow_add b0 _ _).symm]
    have h := (le_div_iff₀ (sub_pos.mpr b1)).mp enough
    have he : (1:ℝ)+(-1+ε)=ε := by ring
    rw [he]
    linarith
  have integ := digitalProductKernel_integral_bound b (by omega) gcont
    (digitalBernoulliPowerPeriod θ s) (fun t => by dsimp [g]; positivity)
    _ cPos hg k
  simp_rw [digitalWeightedFullProduct]
  rw [Real.rpow_mul_natCast b0.le]
  simpa only [digitalProductNormAt,g] using integ

open Finset
open TwoOrbitPerturb

/-- A word below the cutoff has no nonzero digit at or above that cutoff.
The resulting fixed upper digits contribute one factor of \(1-\theta\) each. -/
theorem digitalWordSmallMass {b k ℓ : ℕ} (hb : 2 ≤ b) (hℓ : ℓ ≤ k)
    {θ : ℝ} (hθlo : 1 / 4 ≤ θ) (hθhi : θ ≤ 3 / 4) :
    (∑ A ∈ (range k).powerset with digitalWord b A < b ^ ℓ,
      probWU (fun _ => θ) (range k) A) ≤ (3 / 4 : ℝ) ^ (k - ℓ) := by
  classical
  let U := range k
  let low := range ℓ
  let high := U \ low
  let p : ℕ → ℝ := fun _ => θ
  have hSub : low ⊆ U := range_mono hℓ
  have hUnion : low ∪ high = U := union_sdiff_of_subset hSub
  have hDisj : Disjoint low high := disjoint_left.mpr fun _ hi hh =>
    (mem_sdiff.mp hh).2 hi
  have hSelection : (U.powerset.filter (fun A => digitalWord b A < b ^ ℓ)) ⊆
      low.powerset := by
    intro A hA
    apply mem_powerset.mpr
    intro i hi
    refine mem_range.mpr ?_
    by_contra! hli
    have hPow : b ^ ℓ ≤ b ^ i := Nat.pow_le_pow_right (by omega) hli
    have hDigit : b ^ i ≤ digitalWord b A :=
      single_le_sum (f := fun j => b ^ j) (fun j _ => Nat.zero_le _) hi
    exact (not_lt_of_ge (hPow.trans hDigit)) (mem_filter.mp hA).2
  have hMass (A : Finset ℕ) : 0 ≤ probWU p U A :=
    probWU_nonneg _ (fun _ => by linarith) (fun _ => by linarith) _ _
  have hFactor (A : Finset ℕ) (hA : A ∈ low.powerset) :
      probWU p U A = probWU p low A * probWU p high ∅ := by
    rw [← hUnion]
    simpa only [union_empty] using probWU_union_disjoint p hDisj
      (mem_powerset.mp hA) (empty_subset high)
  have hHigh : high.card = k - ℓ := by
    simpa [U, low, high] using card_sdiff_of_subset hSub
  change (∑ A ∈ U.powerset with digitalWord b A < b ^ ℓ, probWU p U A) ≤ _
  calc
    _ ≤ ∑ A ∈ low.powerset, probWU p U A :=
      sum_le_sum_of_subset_of_nonneg hSelection fun A _ _ => hMass A
    _ = ∑ A ∈ low.powerset, probWU p low A * probWU p high ∅ :=
      sum_congr rfl hFactor
    _ = probWU p high ∅ := by rw [← sum_mul, sum_probWU_eq_one, one_mul]
    _ = (1 - θ) ^ (k - ℓ) := by simp [probWU, p, hHigh]
    _ ≤ _ := pow_le_pow_left₀ (by linarith) (by linarith) _

theorem digitalSuffixCutoff {H b k X : ℕ} (hX : 0 < (X : ℝ))
    (hScale : (b : ℝ) ^ (k / 100) ≤ (X : ℝ) ^ (1 / 20 : ℝ))
    (hH : (H : ℝ) * (X : ℝ) ^ (-(61 / 400) : ℝ) ≤ 1) :
    (((H * b ^ (k / 100) : ℕ) : ℝ)) ≤ (X : ℝ) ^ (81 / 400 : ℝ) := by
  push_cast
  calc
    _ ≤ (H : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_left hScale (by positivity)
    _ = ((H : ℝ) * (X : ℝ) ^ (-(61 / 400) : ℝ)) * (X : ℝ) ^ (81 / 400 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hX]
      norm_num
    _ ≤ _ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg hX.le (81 / 400 : ℝ))

open Finset
open TwoOrbitPerturb

/-- The union of the large divisor classes has small Bernoulli mass. A class
is specified by the subset of modes whose moduli divide the scaled word. -/
theorem digitalWordLargeDivisorClassMass {ι : Type*} [DecidableEq ι]
    (modes : Finset ι) (freq : ι → ℕ) {N b k ℓ H : ℕ} {Q θ : ℝ}
    (hN : modes.card ≤ N) (hb : 2 ≤ b) (hℓ : ℓ ≤ k) (hH : 0 < H)
    (hCut : (((H * b ^ ℓ : ℕ) : ℝ)) ≤ Q) (hθlo : 1 / 4 ≤ θ) (hθhi : θ ≤ 3 / 4) :
    (∑ A ∈ (range k).powerset with Q <
        (((modes.filter (fun i => freq i ∣ H * digitalWord b A)).lcm freq : ℕ) : ℝ),
        probWU (fun _ => θ) (range k) A) ≤ (2 : ℝ) ^ N * (3 / 4 : ℝ) ^ ℓ := by
  classical
  let words := (range k).powerset
  let signatures := modes.powerset.filter (fun T => Q < ((T.lcm freq : ℕ) : ℝ))
  let classOf (A : Finset ℕ) := modes.filter (fun i => freq i ∣ H * digitalWord b A)
  let mass (A : Finset ℕ) := probWU (fun _ => θ) (range k) A
  have hMass (A : Finset ℕ) : 0 ≤ mass A :=
    probWU_nonneg _ (fun _ => by linarith) (fun _ => by linarith) _ _
  let contribution (T : Finset ι) (A : Finset ℕ) :=
    if T.lcm freq ∣ H * digitalWord b A then mass A else 0
  have hRow (A : Finset ℕ) :
      (if Q < (((classOf A).lcm freq : ℕ) : ℝ) then mass A else 0) ≤
        ∑ T ∈ signatures, contribution T A := by
    have hEntry (T : Finset ι) : 0 ≤ contribution T A := by
      unfold contribution
      split_ifs <;> simp [hMass A]
    by_cases h : Q < (((classOf A).lcm freq : ℕ) : ℝ)
    · have hSignature : classOf A ∈ signatures :=
        mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), h⟩
      have hDvd : (classOf A).lcm freq ∣ H * digitalWord b A :=
        lcm_dvd (fun _ hi => (mem_filter.mp hi).2)
      have hpicked : contribution (classOf A) A = mass A := if_pos hDvd
      have hsingle := single_le_sum (f := fun T => contribution T A)
        (fun T _ => hEntry T) hSignature
      rw [hpicked] at hsingle
      rw [if_pos h]
      exact hsingle
    · simpa [h] using (sum_nonneg fun T _ => hEntry T :
        0 ≤ ∑ T ∈ signatures, contribution T A)
  have hColumn (T : Finset ι) (hT : T ∈ signatures) :
      (∑ A ∈ words, contribution T A) ≤ (3 / 4 : ℝ) ^ ℓ := by
    have hThreshold : H * b ^ ℓ ≤ T.lcm freq := by
      exact_mod_cast hCut.trans (mem_filter.mp hT).2.le
    have h := digitalWordResidueMass (q := T.lcm freq) (r := 0)
      hb hℓ hH hThreshold θ hθlo hθhi
    simpa only [words, contribution, mass, sum_filter, Nat.modEq_zero_iff_dvd] using h
  have hCard : signatures.card ≤ 2 ^ N := by
    calc
      _ ≤ modes.powerset.card := card_le_card (filter_subset _ _)
      _ = 2 ^ modes.card := card_powerset _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hN
  change (∑ A ∈ words with Q < (((classOf A).lcm freq : ℕ) : ℝ), mass A) ≤ _
  calc
    _ = ∑ A ∈ words, if Q < (((classOf A).lcm freq : ℕ) : ℝ) then mass A else 0 := sum_filter ..
    _ ≤ ∑ A ∈ words, ∑ T ∈ signatures, contribution T A := sum_le_sum fun A _ => hRow A
    _ = ∑ T ∈ signatures, ∑ A ∈ words, contribution T A := sum_comm
    _ ≤ ∑ _ ∈ signatures, (3 / 4 : ℝ) ^ ℓ := sum_le_sum hColumn
    _ = (signatures.card : ℝ) * (3 / 4 : ℝ) ^ ℓ := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)


open Finset

namespace GoldbachSparseRecovery

private def mass (k j i : ℕ) : ℕ :=
  k.choose i * j^i * (k-j)^(k-i)

private theorem mass_step (k j i : ℕ) (hi : i < k) :
    mass k j i * ((k-i)*j) = mass k j (i+1) * ((i+1)*(k-j)) := by
  have he : k-i = k-(i+1)+1 := by omega
  have hc := Nat.choose_succ_right_eq k i
  unfold mass
  rw [he, pow_succ (k-j), pow_succ j i]
  have hcancel : k-(i+1)+1 = k-i := he.symm
  calc
    _ = (k.choose i * (k-i)) * (j^i*j) * ((k-j)^(k-(i+1))*(k-j)) := by
      rw [hcancel]
      ring
    _ = _ := by rw [← hc]; ring

private theorem mass_increasing {k j i : ℕ} (hj : j < k) (hi : i < j) :
    mass k j i ≤ mass k j (i+1) := by
  have hratio : (i+1)*(k-j) ≤ (k-i)*j := by
    calc
      _ ≤ j*(k-i) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := Nat.mul_comm _ _
  have hpos : 0 < (i+1)*(k-j) := Nat.mul_pos (by omega) (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  exact (Nat.mul_le_mul_left _ hratio).trans_eq (mass_step k j i (hi.trans hj))

private theorem mass_decreasing {k j i : ℕ} (hi : j ≤ i) (hik : i < k) :
    mass k j (i+1) ≤ mass k j i := by
  have hratio : (k-i)*j ≤ (i+1)*(k-j) := by
    calc
      _ ≤ (k-j)*(i+1) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := Nat.mul_comm _ _
  have hpos : 0 < (i+1)*(k-j) := Nat.mul_pos (by omega) (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  exact (mass_step k j i hik).symm.le.trans (Nat.mul_le_mul_left _ hratio)

private theorem mass_le_at_weight {k j : ℕ} (hj₀ : 0 < j) (hj₁ : j < k) :
    ∀ i ≤ k, mass k j i ≤ mass k j j := by
  have up : ∀ l i, i ≤ l → l ≤ j → mass k j i ≤ mass k j l := by
    intro l
    induction l with
    | zero =>
      intro i hi _
      have : i = 0 := by omega
      subst i
      exact le_rfl
    | succ l ih =>
      intro i hi hl
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · exact le_rfl
      · exact (ih i (by omega) (by omega)).trans (mass_increasing hj₁ (by omega))
  have down : ∀ i, i ≤ k → j ≤ i → mass k j i ≤ mass k j j := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hik hji
      rcases Nat.eq_or_lt_of_le hji with he | he
      · rw [he]
      · exact (mass_decreasing (by omega) (by omega)).trans (ih (by omega) (by omega))
  intro i hik
  rcases le_or_gt i j with hij | hji
  · exact up j i hij le_rfl
  · exact down i hik hji.le

/-- The central binomial mass at parameter j/k is at least the average mass. -/
theorem binomial_weight_lower (k j : ℕ) (hj₀ : 0 < j) (hj₁ : j < k) :
    k^k ≤ (k+1) * (k.choose j * j^j * (k-j)^(k-j)) := by
  have hj : j + (k-j) = k := by omega
  rw [← hj, add_pow, hj]
  calc
    _ = ∑ i ∈ range (k+1), mass k j i := by
      apply sum_congr rfl
      intro i _
      simp [mass, mul_comm, mul_left_comm, mul_assoc]
    _ ≤ ∑ _i ∈ range (k+1), mass k j j :=
      sum_le_sum (fun i hi => mass_le_at_weight hj₀ hj₁ i (by have := mem_range.mp hi; omega))
    _ = _ := by simp [mass]

/-- At its mean parameter, the binomial layer carries at least the average mass. -/
theorem normalized_binomial_weight_lower (k j : ℕ) (hj₀ : 0 < j) (hj₁ : j < k) :
    (1 : ℝ) / ((k : ℝ) + 1) ≤
      (k.choose j : ℝ) * ((j : ℝ) / k)^j * (1 - (j : ℝ) / k)^(k-j) := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast (hj₀.trans hj₁)
  have hs : 1 - (j : ℝ) / k = ((k-j : ℕ) : ℝ) / k := by
    rw [Nat.cast_sub hj₁.le]
    field_simp
  rw [hs, div_pow, div_pow]
  rw [← mul_div_assoc (k.choose j : ℝ) ((j : ℝ)^j) ((k : ℝ)^j)]
  rw [div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hj₁.le]
  apply (div_le_div_iff₀ (by positivity) (pow_pos hk k)).2
  rw [one_mul, mul_comm (k.choose j * (j : ℝ)^j * ((k-j : ℕ) : ℝ)^(k-j))]
  exact_mod_cast binomial_weight_lower k j hj₀ hj₁

/-- A bound on mass of a constant-weight subfamily bounds its relative cardinality. -/
theorem relative_slice_card_le {k N e : ℕ} (hN : 0 < N) {w M : ℝ}
    (hLayer : (1 : ℝ) / ((k : ℝ) + 1) ≤ (N : ℝ) * w)
    (hBad : (e : ℝ) * w ≤ M) :
    (e : ℝ) / (N : ℝ) ≤ ((k : ℝ) + 1) * M := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hLayer' := (div_le_iff₀ hk).1 hLayer
  apply (div_le_iff₀ hN').2
  calc
    (e : ℝ) = (e : ℝ) * 1 := by ring
    _ ≤ (e : ℝ) * ((N : ℝ) * w * ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hLayer' (by positivity)
    _ = ((k : ℝ) + 1) * ((e : ℝ) * w) * (N : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBad hk.le) hN'.le


end GoldbachSparseRecovery

open Finset TwoOrbitPerturb
open scoped BigOperators

namespace GoldbachSparseRecovery

private def digitAt (b n i : ℕ) : ℕ := Nat.mod (n / b^i) b

noncomputable def digitalSlice (b k j : ℕ) : Finset ℕ := by
  classical
  exact (range (b^k)).filter (fun n => (∀ i < k, digitAt b n i ≤ 1) ∧
    ((range k).filter (fun i => digitAt b n i = 1)).card = j)

private theorem word_eq_mask_sum {b k : ℕ} {A : Finset ℕ} (hA : A ⊆ range k) :
    (∑ i : Fin k, (if (i : ℕ) ∈ A then 1 else 0)*b^(i:ℕ)) = digitalWord b A := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (if i ∈ A then 1 else 0)*b^i)]
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  have e : (range k).filter (fun i => i ∈ A) = A := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right, fun hi => ⟨hA hi, hi⟩⟩
  rw [e]
  rfl

private theorem slice_image {b k j : ℕ} (hb : 2 ≤ b) :
    ((range k).powersetCard j).image (digitalWord b) = digitalSlice b k j := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hn
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hA
    obtain ⟨hD,hDecode⟩ := digitalWordDecode hb hSub
    unfold digitalSlice
    refine mem_filter.mpr ⟨mem_range.mpr hD, ?_, ?_⟩
    · intro i hi
      have hd : digitAt b (digitalWord b A) i = if i ∈ A then 1 else 0 := hDecode ⟨i,hi⟩
      rw [hd]
      split <;> omega
    · have hId : (range k).filter (fun i => digitAt b (digitalWord b A) i = 1) = A := by
        ext i
        by_cases hi : i < k
        · have hd : digitAt b (digitalWord b A) i = if i ∈ A then 1 else 0 := hDecode ⟨i,hi⟩
          by_cases h : i ∈ A <;> simp [hi,hd,h]
        · have h : i ∉ A := fun h => hi (mem_range.mp (hSub h))
          simp [hi,h]
      rw [hId, hCard]
  · intro hn
    unfold digitalSlice at hn
    obtain ⟨hnK,hnDigits,hnCard⟩ := mem_filter.mp hn
    let A := (range k).filter (fun i => digitAt b n i = 1)
    have hA : A ⊆ range k := filter_subset _ _
    refine mem_image.mpr ⟨A,mem_powersetCard.mpr ⟨hA,hnCard⟩,?_⟩
    have hcast (i : Fin k) :
        (if (i:ℕ) ∈ A then 1 else 0) = digitAt b n (i:ℕ) := by
      have hi := i.isLt
      by_cases he : digitAt b n (i:ℕ) = 1
      · simp [A,hi,he]
      · have hz : digitAt b n (i:ℕ) = 0 := by have := hnDigits (i:ℕ) hi; omega
        simp [A,hi,hz]
    calc
      digitalWord b A = ∑ i : Fin k, (if (i:ℕ) ∈ A then 1 else 0)*b^(i:ℕ) :=
        (word_eq_mask_sum hA).symm
      _ = ∑ i : Fin k, digitAt b n (i:ℕ)*b^(i:ℕ) :=
        sum_congr rfl (fun i _ => by rw [hcast])
      _ = n := (sparseRadixTrunc b k n hb).trans (Nat.mod_eq_of_lt (mem_range.mp hnK))

private theorem slice_card {b k j : ℕ} (hb : 2 ≤ b) :
    (digitalSlice b k j).card = k.choose j := by
  rw [← slice_image hb, card_image_of_injOn, card_powersetCard, card_range]
  intro A hA B hB hEq
  exact digitalWordInject hb (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hB).1 hEq

private theorem slice_filter_card {b k j : ℕ} (hb : 2 ≤ b)
    (P : ℕ → Prop) [DecidablePred P] :
    ((digitalSlice b k j).filter P).card =
      (((range k).powersetCard j).filter (fun A => P (digitalWord b A))).card := by
  classical
  let T := (range k).powersetCard j
  have hImg : (digitalSlice b k j).filter P =
      (T.filter (fun A => P (digitalWord b A))).image (digitalWord b) := by
    ext n
    rw [← slice_image hb]
    change n ∈ (T.image (digitalWord b)).filter P ↔ _
    constructor
    · intro hn
      obtain ⟨hn,hP⟩ := mem_filter.mp hn
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hn
      exact mem_image.mpr ⟨A,mem_filter.mpr ⟨hA,hP⟩,rfl⟩
    · intro hn
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hn
      obtain ⟨hA,hP⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨mem_image.mpr ⟨A,hA,rfl⟩,hP⟩
  rw [hImg, card_image_of_injOn]
  intro A hA B hB hEq
  exact digitalWordInject hb
    (mem_powersetCard.mp (mem_filter.mp hA).1).1
    (mem_powersetCard.mp (mem_filter.mp hB).1).1 hEq

private theorem normalized_slice_bound {b k j : ℕ} (hb : 2 ≤ b)
    (hj0 : 0 < j) (hjk : j < k)
    (P : ℕ → Prop) [DecidablePred P] (M : ℝ)
    (hMass : (∑ A ∈ (range k).powerset with P (digitalWord b A),
      probWU (fun _ => (j:ℝ)/k) (range k) A) ≤ M) :
    (((digitalSlice b k j).filter P).card : ℝ) / ((digitalSlice b k j).card : ℝ) ≤
      ((k:ℝ)+1)*M := by
  classical
  let θ : ℝ := (j:ℝ)/k
  let w := θ^j*(1-θ)^(k-j)
  let T := ((range k).powersetCard j).filter (fun A => P (digitalWord b A))
  let U := (range k).powerset.filter (fun A => P (digitalWord b A))
  have θ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have θ1 : θ ≤ 1 := by
    dsimp only [θ]
    have hk : (0:ℝ) < k := by exact_mod_cast (hj0.trans hjk)
    exact (div_le_iff₀ hk).mpr (by simpa only [one_mul] using (show (j:ℝ) ≤ k by exact_mod_cast hjk.le))
  have hsub : T ⊆ U := by
    intro A hA
    obtain ⟨hA,hP⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨mem_powerset.mpr (mem_powersetCard.mp hA).1,hP⟩
  have hWeight (A : Finset ℕ) (hA : A ∈ T) : probWU (fun _ => θ) (range k) A = w := by
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp (mem_filter.mp hA).1
    have hDiff : ((range k) \ A).card = k-j := by rw [card_sdiff_of_subset hSub,card_range,hCard]
    simp only [probWU,prod_const,hCard,hDiff,w]
  have hBad : (T.card:ℝ)*w ≤ M := by
    calc
      _ = ∑ _A ∈ T, w := by simp only [sum_const, nsmul_eq_mul]
      _ = ∑ A ∈ T, probWU (fun _ => θ) (range k) A :=
        sum_congr rfl (fun A hA => (hWeight A hA).symm)
      _ ≤ ∑ A ∈ U, probWU (fun _ => θ) (range k) A :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
          probWU_nonneg (fun _ => θ) (fun _ => θ0) (fun _ => θ1) _ _)
      _ ≤ M := hMass
  rw [slice_card hb,slice_filter_card hb P]
  change (T.card:ℝ)/(k.choose j:ℝ) ≤ ((k:ℝ)+1)*M
  apply relative_slice_card_le (Nat.choose_pos hjk.le) ?_ hBad
  simpa only [w,mul_assoc,θ] using normalized_binomial_weight_lower k j hj0 hjk

theorem digitalSliceCardBound (b : ℕ) (hb : 2 ≤ b) (P : ℕ → Prop) [DecidablePred P]
    (A η : ℝ) (hA : 0 < A) (hη : 0 < η) (K : ℕ)
    (hMass : ∀ k : ℕ, K ≤ k → ∀ θ : ℝ, 1/4 ≤ θ → θ ≤ 3/4 →
      (∑ W ∈ (range k).powerset with P (digitalWord b W),
        probWU (fun _ => θ) (range k) W) ≤ A*(b:ℝ)^(-η*(k:ℝ))) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k j : ℕ,
      k ≤ 4*j → 4*j ≤ 3*k → let S := digitalSlice b k j;
        ((S.filter P).card:ℝ) ≤ C*(1+(S.card:ℝ))^(1-δ) := by
  have hb1 : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0 := zero_lt_one.trans hb1
  have hlog := Real.log_pos hb1
  let ρ := (η/2)*Real.log (b:ℝ)
  let D := 1/ρ+1
  let δ := min (η/2) (1/2)
  let T := max K 1
  let C := A*D+((b:ℝ)^T)^δ
  have hρ : 0 < ρ := mul_pos (half_pos hη) hlog
  have hD : 0 < D := add_pos (one_div_pos.mpr hρ) zero_lt_one
  have hδ : 0 < δ := lt_min (half_pos hη) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδη : δ ≤ η/2 := min_le_left _ _
  have hSmallC : 0 < ((b:ℝ)^T)^δ := Real.rpow_pos_of_pos (pow_pos hb0 _) _
  have hC : 0 < C := add_pos (mul_pos hA hD) hSmallC
  have poly (k : ℕ) : ((k:ℝ)+1) ≤ D*(b:ℝ)^((η/2)*(k:ℝ)) := by
    let z := ρ*(k:ℝ)
    have hz : 0 ≤ z := mul_nonneg hρ.le (Nat.cast_nonneg _)
    have he := Real.add_one_le_exp z
    have hk : (k:ℝ) ≤ (1/ρ)*Real.exp z := by
      rw [one_div,mul_comm,← div_eq_mul_inv]
      exact (le_div_iff₀ hρ).mpr (by dsimp only [z] at he; nlinarith only [he])
    have h1 : (1:ℝ) ≤ Real.exp z := by linarith only [he,hz]
    have hpow : Real.exp z = (b:ℝ)^((η/2)*(k:ℝ)) := by
      rw [Real.rpow_def_of_pos hb0]
      congr 1
      dsimp only [z,ρ]
      ring
    calc
      _ ≤ (1/ρ)*Real.exp z+Real.exp z := add_le_add hk h1
      _ = _ := by rw [hpow]; dsimp only [D]; ring
  refine ⟨δ,C,hδ,hδ1,hC,?_⟩
  intro k j hlow hhigh
  let S := digitalSlice b k j
  let x : ℝ := S.card
  let e : ℝ := (S.filter P).card
  have x0 : 0 ≤ x := Nat.cast_nonneg _
  have eX : e ≤ x := by dsimp only [e,x]; exact_mod_cast card_filter_le S P
  have xBig : x ≤ (b:ℝ)^k := by
    have hsc : S.card ≤ b^k := (card_filter_le _ _).trans_eq (card_range _)
    change (S.card : ℝ) ≤ (b : ℝ)^k
    exact_mod_cast hsc
  change e ≤ C*(1+x)^(1-δ)
  by_cases hx : x = 0
  · rw [hx] at eX
    exact eX.trans (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _))
  have hxpos : 0 < x := lt_of_le_of_ne x0 (Ne.symm hx)
  have hsplit : x = x^δ*x^(1-δ) := by rw [← Real.rpow_add hxpos]; simp
  have hfac0 : 0 ≤ x^(1-δ) := Real.rpow_nonneg x0 _
  have hpowX : x^δ ≤ (b:ℝ)^(δ*(k:ℝ)) := by
    have h := Real.rpow_le_rpow x0 xBig hδ.le
    rw [← Real.rpow_natCast,← Real.rpow_mul hb0.le,mul_comm (k:ℝ)] at h
    exact h
  have hCore : e ≤ C*x^(1-δ) := by
    by_cases hkT : T ≤ k
    · have hk0 : 0 < k := by have := (le_max_right K 1).trans hkT; omega
      have hj0 : 0 < j := by omega
      have hjk : j < k := by omega
      have hkR : (0:ℝ) < k := by exact_mod_cast hk0
      have hθl : (1/4:ℝ) ≤ (j:ℝ)/k := by
        apply (le_div_iff₀ hkR).mpr
        have h : (k:ℝ) ≤ 4*(j:ℝ) := by exact_mod_cast hlow
        linarith only [h]
      have hθu : (j:ℝ)/k ≤ (3/4:ℝ) := by
        apply (div_le_iff₀ hkR).mpr
        have h : 4*(j:ℝ) ≤ 3*(k:ℝ) := by exact_mod_cast hhigh
        linarith only [h]
      have hR := normalized_slice_bound hb hj0 hjk P _
        (hMass k ((le_max_left _ _).trans hkT) _ hθl hθu)
      change e/x ≤ ((k:ℝ)+1)*(A*(b:ℝ)^(-η*(k:ℝ))) at hR
      have hR' : e/x ≤ (A*D)*(b:ℝ)^(-(η/2)*(k:ℝ)) := by
        refine hR.trans ?_
        calc
          _ ≤ (D*(b:ℝ)^((η/2)*(k:ℝ)))*(A*(b:ℝ)^(-η*(k:ℝ))) :=
            mul_le_mul_of_nonneg_right (poly k) (by positivity)
          _ = (A*D)*((b:ℝ)^((η/2)*(k:ℝ))*(b:ℝ)^(-η*(k:ℝ))) := by ring
          _ = _ := by rw [← Real.rpow_add hb0]; congr 2 <;> ring
      have hMono : (b:ℝ)^(-(η/2)*(k:ℝ))*(b:ℝ)^(δ*(k:ℝ)) ≤ 1 := by
        rw [← Real.rpow_add hb0,← Real.rpow_zero (b:ℝ)]
        apply Real.rpow_le_rpow_of_exponent_le hb1.le
        have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδη) (Nat.cast_nonneg k : (0:ℝ)≤k)
        linarith only [h]
      have hCoeff : (A*D)*(b:ℝ)^(-(η/2)*(k:ℝ))*x^δ ≤ A*D := by
        calc
          _ ≤ (A*D)*(b:ℝ)^(-(η/2)*(k:ℝ))*(b:ℝ)^(δ*(k:ℝ)) :=
            mul_le_mul_of_nonneg_left hpowX (by positivity)
          _ = (A*D)*((b:ℝ)^(-(η/2)*(k:ℝ))*(b:ℝ)^(δ*(k:ℝ))) := by ring
          _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hMono (by positivity : 0 ≤ A*D)
      calc
        e ≤ (A*D)*(b:ℝ)^(-(η/2)*(k:ℝ))*x := (div_le_iff₀ hxpos).mp hR'
        _ = ((A*D)*(b:ℝ)^(-(η/2)*(k:ℝ))*x^δ)*x^(1-δ) := by nth_rw 1 [hsplit]; ring
        _ ≤ (A*D)*x^(1-δ) := mul_le_mul_of_nonneg_right hCoeff hfac0
        _ ≤ C*x^(1-δ) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hSmallC.le) hfac0
    · have hxT : x ≤ (b:ℝ)^T := xBig.trans (pow_le_pow_right₀ hb1.le (le_of_not_ge hkT))
      have hδT := Real.rpow_le_rpow x0 hxT hδ.le
      calc
        e ≤ x := eX
        _ = x^δ*x^(1-δ) := hsplit
        _ ≤ ((b:ℝ)^T)^δ*x^(1-δ) := mul_le_mul_of_nonneg_right hδT hfac0
        _ ≤ C*x^(1-δ) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hfac0
  exact hCore.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow x0 (by linarith) (sub_nonneg.mpr hδ1.le)) hC.le)

end GoldbachSparseRecovery


-- The signed floor is adapted from the accepted BinaryShiftExceptionUnion proof.
-- Returning its small-class cutoff explicitly lets the digital residue bound apply.

open Finset Filter Complex GoldbachWeightedMajorResidual GoldbachWeightedException GoldbachSignedPairs
open scoped Classical

namespace MovingRecoveredMajor

-- The elementary cutoff construction comes from BinaryShiftExceptionUnion.
private theorem sparse_nominal_cutoff_bounds (X : ℕ) (hX : 2^200≤4*X) :
    let x := (((4*X:ℕ):ℝ))
    let y := x^(41/200:ℝ)
    x^(203/1000:ℝ)≤2*(⌊y⌋₊:ℝ) ∧ x^(1/5:ℝ)≤(⌊y⌋₊:ℝ) ∧ (⌊y⌋₊:ℝ)≤y := by
  intro x y
  have hXr : (2:ℝ)^200≤x := by
    change (2:ℝ)^200≤((4*X:ℕ):ℝ)
    exact_mod_cast hX
  have hx1 : 1≤x := (show (1:ℝ)≤(2:ℝ)^200 by norm_num).trans hXr
  have hx0 : 0<x := zero_lt_one.trans_le hx1
  have ha := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤(2:ℝ)^200) hXr
    (by norm_num : (0:ℝ)≤1/200)
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)] at ha
  norm_num at ha
  have hm : 2*x^(1/5:ℝ)≤y := calc
    _ ≤ x^(1/200:ℝ)*x^(1/5:ℝ) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = y := by rw [←Real.rpow_add hx0]; norm_num [y]
  have hy0 : 0≤y := Real.rpow_nonneg hx0.le _
  have h1 : 1≤x^(1/5:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hfloor : y < (⌊y⌋₊:ℝ)+1 := Nat.lt_floor_add_one y
  have hpow : x^(203/1000:ℝ)≤y := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  refine ⟨hpow.trans ?_,?_,Nat.floor_le hy0⟩
  · linarith only [hfloor,hm,h1]
  · linarith only [hfloor,hm,h1]

private noncomputable def sparseNominalCutoff : GoldbachMajorCutoff where
  value X := ⌊((4*X:ℕ):ℝ)^(41/200:ℝ)⌋₊
  lower X hX := (sparse_nominal_cutoff_bounds X hX).1
  principalLower X hX := (sparse_nominal_cutoff_bounds X hX).2.1
  upper X hX := (sparse_nominal_cutoff_bounds X hX).2.2

section

variable [GoldbachMajorCutoff]

private theorem moving_recovered_norm_sub_triangle (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by
  rw [show a-c = (a-b)+(b-c) by ring]
  exact norm_add_le _ _

set_option maxHeartbeats 3500000 in
private theorem recovered_signed_floor {θ η L : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hSharp : FixedModulusClassBound θ) (hη : 0 < η) (hL : 0 ≤ L)
    (hSep : SeparatedSpectralCutoff η L)
    (hCapped : ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → Even m →
      ‖shortSmoothCoefficient X m-cappedSmoothCoefficient X m L‖ ≤
        ((1-θ)/40)*(X:ℝ)*globalOrdinarySingularSeries m) :
    ∃ (H : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
      (∀ᶠ X : ℕ in atTop, ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        (classModulus (cappedGlobalModes X L) globalLevel H m : ℝ) ≤ (X : ℝ)^(81/400 : ℝ) →
          c * (X : ℝ) ≤ (shortSignedCoefficient X m).re) := by
  let ε := (1-θ)/40
  have hε : 0 < ε := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  obtain ⟨K,H,hK,hH,hSupport⟩ := eventually_norm_capped_sub_supported_le hε L
  obtain ⟨A,hA,hFull⟩ := eventually_norm_supportedSmooth_sub_full_le hη hSep (H:=H) hK
  obtain ⟨T,hT,hCompact⟩ := eventually_norm_supportedFull_sub_compact_le hε L K H
  obtain ⟨s,hs,hSing⟩ := globalOrdinarySingularSeries_pos_uniform
  have hSharp' := eventually_compact_class_mass_bound (K:=K) hθ hSharp hH hL
    (zero_le_one.trans hT)
  refine ⟨H,((1-θ)/8)*s,hH,mul_pos (by linarith only [hθ₁]) hs,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_norm_shortSigned_sub_smooth_le hε,
    hCapped,hSupport,hFull,hCompact,hSharp',
    eventually_const_mul_neg_power_le (div_pos hη (by norm_num : (0:ℝ)<16)) hε A,
    eventually_compactFullCoefficient_re_lower hK hH hL (zero_le_one.trans hT) hθ₁.le]
    with X hX hsmooth hcap hsupp hfull hcompact hsharp hSmall hP m hm he hMod
  obtain ⟨hm₁,hm₂⟩ := GoldbachCenterWindows.mem_centralWindow.mp hm
  have hm0 : 0 < m := by omega
  have hmX : m ≤ 4*X := by omega
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0<X from hX)
  have hLeft : (5/2:ℝ)*(X:ℝ) ≤ (m:ℝ) := by
    have h' : (5:ℝ)*(X:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hm₁
    linarith only [h']
  have hRight : (m:ℝ) ≤ (7/2:ℝ)*(X:ℝ) := by
    have h' : (2:ℝ)*(m:ℝ) ≤ 7*(X:ℝ) := by exact_mod_cast hm₂
    linarith only [h']
  let S := globalOrdinarySingularSeries m
  have hS : 0 ≤ S := (hs.trans (hSing m hm0 he)).le
  have a₁ := hsmooth m hm0 he
  have a₂ := hcap m hm0 he
  have a₃ := hsupp m hm0 he
  have a₄ : ‖supportedSmoothCoefficient X m L K H-supportedFullCoefficient X m L K H‖ ≤
      ε*(X:ℝ)*S := (hfull m hm0 hmX he hLeft hRight).trans (by
    change A*(X:ℝ)*S*(X:ℝ)^(-(η/16)) ≤ ε*(X:ℝ)*S
    calc
      _ = (A*(X:ℝ)^(-(η/16)))*((X:ℝ)*S) := by ring
      _ ≤ ε*((X:ℝ)*S) := mul_le_mul_of_nonneg_right hSmall (mul_nonneg hx.le hS)
      _ = _ := by ring)
  have a₅ := hcompact m hm0 hLeft hRight
  have hErr : ‖shortSignedCoefficient X m-compactFullCoefficient X m L T K H‖ ≤
      5*ε*(X:ℝ)*S := by
    calc
      _ ≤ ‖shortSignedCoefficient X m-shortSmoothCoefficient X m‖+
        ‖shortSmoothCoefficient X m-cappedSmoothCoefficient X m L‖+
        ‖cappedSmoothCoefficient X m L-supportedSmoothCoefficient X m L K H‖+
        ‖supportedSmoothCoefficient X m L K H-supportedFullCoefficient X m L K H‖+
        ‖supportedFullCoefficient X m L K H-compactFullCoefficient X m L T K H‖ := by
          have h₁ := moving_recovered_norm_sub_triangle (shortSignedCoefficient X m) (supportedFullCoefficient X m L K H)
            (compactFullCoefficient X m L T K H)
          have h₂ := moving_recovered_norm_sub_triangle (shortSignedCoefficient X m) (supportedSmoothCoefficient X m L K H)
            (supportedFullCoefficient X m L K H)
          have h₃ := moving_recovered_norm_sub_triangle (shortSignedCoefficient X m) (cappedSmoothCoefficient X m L)
            (supportedSmoothCoefficient X m L K H)
          have h₄ := moving_recovered_norm_sub_triangle (shortSignedCoefficient X m) (shortSmoothCoefficient X m)
            (cappedSmoothCoefficient X m L)
          linarith only [h₁,h₂,h₃,h₄]
      _ ≤ _ := by linarith only [a₁,a₂,a₃,a₄,a₅,
        show (1-θ)/40*(X:ℝ)*S = ε*(X:ℝ)*S by rfl]
  have hRe : (compactFullCoefficient X m L T K H).re-5*ε*(X:ℝ)*S ≤ (shortSignedCoefficient X m).re := by
    have hh := (neg_le_neg (Complex.abs_re_le_norm
      (shortSignedCoefficient X m-compactFullCoefficient X m L T K H))).trans
      (neg_abs_le (shortSignedCoefficient X m-compactFullCoefficient X m L T K H).re)
    rw [Complex.sub_re] at hh
    linarith only [hErr,hh]
  have hFloor := hP m hm0 he hLeft hRight (hsharp m hm0 hMod)
  calc
    _ ≤ ((1-θ)/8)*(X:ℝ)*S := by
      have hs' := (hSing m hm0 he).le
      have hfac : 0 ≤ ((1-θ)/8)*(X:ℝ) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hθ₁.le) (by norm_num)) hx.le
      calc
        _ = ((1-θ)/8)*(X:ℝ)*s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs' hfac
    _ ≤ _ := by
      have hr : ((1-θ)/8)*(X:ℝ)*S = (1-θ)*((X:ℝ)/4)*S-5*ε*(X:ℝ)*S := by
        dsimp only [ε]; ring
      linarith only [hFloor,hRe,hr]

end

theorem actual_major_floor :
    ∃ (C : GoldbachMajorCutoff), letI : GoldbachMajorCutoff := C
      ∃ (L : ℝ) (H N : ℕ) (c : ℝ), 0 < H ∧ 0 < c ∧
        (∀ᶠ X : ℕ in atTop, (cappedGlobalModes X L).card ≤ N) ∧
        (∀ᶠ X : ℕ in atTop, ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
          (classModulus (cappedGlobalModes X L) globalLevel H m : ℝ) ≤ (X : ℝ)^(81/400 : ℝ) →
            c * (X : ℝ) ≤ (majorCoefficient X m).re) := by
  obtain ⟨θ,hθ,hθ₁,hSharp⟩ := fixedModulusClassBound_via_public_square
  have hε : 0 < (1-θ)/40 := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  letI : GoldbachMajorCutoff := sparseNominalCutoff
  obtain ⟨L,hL,hLBound⟩ := exists_uniform_gap_cap hε
  obtain ⟨C,η,hη,hSep⟩ := exists_majorCutoff_separated L
  letI : GoldbachMajorCutoff := C
  have hCap := hLBound.mono (fun X h => h C)
  obtain ⟨H,c,hH,hc,hFloor⟩ := recovered_signed_floor hθ hθ₁ hSharp hη hL hSep hCap
  obtain ⟨N,hN⟩ := eventually_capped_mode_card_bounded L
  refine ⟨C,L,H,N,c/2,hH,by positivity,hN,?_⟩
  filter_upwards [hFloor,signed_coefficient_error_le_eventually shortNearArcCorrection
    continuous_shortNearArcCorrection short_near_model_remainder_log_saving hc] with X hf herr
  intro m hm he hMod
  have hs := hf m hm he hMod
  have hd := herr m
  change ‖majorCoefficient X m - shortSignedCoefficient X m‖ ≤ c * (X : ℝ) / 2 at hd
  have hreal := (abs_le.mp (Complex.abs_re_le_norm
    (majorCoefficient X m - shortSignedCoefficient X m))).1
  simp only [Complex.sub_re] at hreal
  linarith only [hs,hd,hreal]

end MovingRecoveredMajor


open Finset

namespace DigitalSparseSliceDyadic

private def boxScale (Z : ℕ) (i : Fin 3) : ℕ :=
  if i.val = 0 then Z / 3 else if i.val = 1 then 4 * Z / 9 else 16 * Z / 27

private def exponents (b k : ℕ) : Finset ℕ :=
  (range (b * k)).filter (fun r => b ^ (k / 2) ≤ 2 * 2 ^ r ∧ 2 ^ r ≤ b ^ k)

/-- Central windows on the dyadic blocks above the small-digit cutoff. -/
def scales (b k : ℕ) : Finset ℕ :=
  (exponents b k).biUnion (fun r => univ.image (boxScale (2 ^ r)))

theorem scales_card (b k : ℕ) : (scales b k).card ≤ 3 * (b * k) := by
  classical
  unfold scales
  calc
    _ ≤ ∑ r ∈ exponents b k, (univ.image (boxScale (2 ^ r))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ exponents b k, 3 := by
      apply Finset.sum_le_sum
      intro r _
      exact Finset.card_image_le.trans_eq (by simp)
    _ = 3 * (exponents b k).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 3 (by
      unfold exponents
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))

private theorem lower_cutoff_ge (b k : ℕ) (hb : 2 ≤ b) (hk : 16 ≤ k) :
    256 ≤ b ^ (k / 2) := by
  calc
    256 = 2 ^ 8 := by norm_num
    _ ≤ b ^ 8 := Nat.pow_le_pow_left hb _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

private theorem boxScale_bounds (Z : ℕ) (hZ : 100 ≤ Z) (i : Fin 3) :
    Z ≤ 4 * boxScale Z i ∧ boxScale Z i ≤ Z := by
  fin_cases i <;> simp [boxScale] <;> omega

theorem scale_bounds {b k X : ℕ} (hb : 2 ≤ b) (hk : 16 ≤ k)
    (hX : X ∈ scales b k) : b ^ (k / 2) ≤ 8 * X ∧ X ≤ b ^ k := by
  classical
  rcases Finset.mem_biUnion.mp hX with ⟨r, hr, hX⟩
  rcases Finset.mem_image.mp hX with ⟨i, _, hi⟩
  obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hr).2
  have hZ : 100 ≤ (2 : ℕ) ^ r := by
    have hsmall := lower_cutoff_ge b k hb hk
    omega
  obtain ⟨h₁, h₂⟩ := boxScale_bounds (2 ^ r) hZ i
  rw [hi] at h₁ h₂
  omega

theorem coverage {b k n : ℕ} (hb : 2 ≤ b) (hk : 16 ≤ k)
    (hnlo : b ^ (k / 2) ≤ n) (hnhi : n < b ^ k) :
    ∃ X ∈ scales b k, n ∈ GoldbachCenterWindows.centralWindow X := by
  classical
  let r := Nat.log 2 n
  let Z : ℕ := 2 ^ r
  have hn0 : n ≠ 0 := by have := lower_cutoff_ge b k hb hk; omega
  have hZlo : Z ≤ n := Nat.pow_log_le_self 2 hn0
  have hZhi : n < 2 * Z := by
    simpa [Z, r, pow_succ, Nat.mul_comm] using
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hcap : b ^ k ≤ 2 ^ (b * k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (show b < 2 ^ b from Nat.lt_two_pow_self).le _
  have hrlt : r < b * k := by
    by_contra! h
    have hpow : (2 : ℕ) ^ (b * k) ≤ Z :=
      Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have hr : r ∈ exponents b k := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hrlt, hnlo.trans hZhi.le, hZlo.trans hnhi.le⟩
  have hZ : 100 ≤ Z := by
    have hsmall := lower_cutoff_ge b k hb hk
    omega
  have takeBox (i : Fin 3) (hi : n ∈ GoldbachCenterWindows.centralWindow (boxScale Z i)) :
      ∃ X ∈ scales b k, n ∈ GoldbachCenterWindows.centralWindow X := by
    refine ⟨boxScale Z i, ?_, hi⟩
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have inWindow (X : ℕ) (hlo : 5 * X ≤ 2 * n) (hhi : 2 * n ≤ 7 * X) :
      n ∈ GoldbachCenterWindows.centralWindow X := by
    unfold GoldbachCenterWindows.centralWindow
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hlo, hhi⟩
  by_cases hfirst : 2 * n ≤ 7 * (Z / 3)
  · exact takeBox 0 (by simpa [boxScale] using inWindow (Z / 3) (by omega) hfirst)
  · by_cases hsecond : 2 * n ≤ 7 * (4 * Z / 9)
    · exact takeBox 1 (by simpa [boxScale] using inWindow (4 * Z / 9) (by omega) hsecond)
    · exact takeBox 2 (by simpa [boxScale] using inWindow (16 * Z / 27) (by omega) (by omega))

/-- Every covered scale eventually exceeds any fixed threshold. -/
theorem scale_ge_of_large_k {b k X N : ℕ} (hb : 2 ≤ b) (hk : 16 ≤ k)
    (hkN : 16 * N ≤ k) (hX : X ∈ scales b k) : N ≤ X := by
  have h₂ : (2 : ℕ) ^ (k / 2) ≤ b ^ (k / 2) := Nat.pow_le_pow_left hb _
  have h₃ : k / 2 < (2 : ℕ) ^ (k / 2) := Nat.lt_two_pow_self
  have h₄ := (scale_bounds hb hk hX).1
  omega

/-- The same suffix length is valid at every selected scale. -/
theorem suffix_power_le_scale {b k X : ℕ} (hb : 2 ≤ b) (hk : 16 ≤ k)
    (hX : X ∈ scales b k) : b ^ (20 * (k / 100)) ≤ X := by
  have he : 3 + 20 * (k / 100) ≤ k / 2 := by omega
  have h8 : 8 ≤ b ^ 3 := by
    simpa using Nat.pow_le_pow_left hb 3
  have hpow : b ^ (3 + 20 * (k / 100)) ≤ b ^ (k / 2) :=
    Nat.pow_le_pow_right (by omega) he
  rw [pow_add] at hpow
  have hh := (Nat.mul_le_mul_right (b ^ (20 * (k / 100))) h8).trans
    (hpow.trans (scale_bounds hb hk hX).1)
  omega

theorem suffix_le_real_scale {b k X : ℕ} (hb : 2 ≤ b) (hk : 16 ≤ k)
    (hX : X ∈ scales b k) : (b : ℝ) ^ (k / 100) ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
  have hnp := suffix_power_le_scale hb hk hX
  rw [Nat.mul_comm 20, pow_mul] at hnp
  have hp : ((b : ℝ) ^ (k / 100)) ^ (20 : ℕ) ≤ (X : ℝ) := by
    exact_mod_cast hnp
  have hbase : 0 ≤ (b : ℝ) ^ (k / 100) := by positivity
  have hmono := Real.rpow_le_rpow (pow_nonneg hbase _) hp (by norm_num : 0 ≤ (1 / 20 : ℝ))
  simpa only [← Real.rpow_natCast_mul hbase, Nat.cast_ofNat, show (20 : ℝ) * (1 / 20) = 1 by norm_num,
    Real.rpow_one] using hmono

theorem negative_power_le_geometric {b k X : ℕ} (hb : 2 ≤ b) (hk : 16 ≤ k)
    (hX : X ∈ scales b k) {γ : ℝ} (hγ : 0 ≤ γ) :
    (X : ℝ) ^ (-γ) ≤ ((2 : ℝ) ^ (-20 * γ)) ^ (k / 100) := by
  have hnat : (2 : ℕ) ^ (20 * (k / 100)) ≤ X :=
    (Nat.pow_le_pow_left hb _).trans (suffix_power_le_scale hb hk hX)
  have hreal : (2 : ℝ) ^ (20 * (k / 100) : ℕ) ≤ (X : ℝ) := by exact_mod_cast hnat
  calc
    _ ≤ ((2 : ℝ) ^ (20 * (k / 100) : ℕ)) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hreal (neg_nonpos.mpr hγ)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring

private theorem sum_biUnion_le_nonneg {α ι : Type*} [DecidableEq α]
    (A : Finset ι) (F : ι → Finset α) (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ A.biUnion F, w x ≤ ∑ i ∈ A, ∑ x ∈ F i, w x := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hs := Finset.sum_union_inter (s₁ := F i) (s₂ := A.biUnion F) (f := w)
    have hp : 0 ≤ ∑ x ∈ F i ∩ A.biUnion F, w x := Finset.sum_nonneg fun x _ => hw x
    linarith only [hs, hp, ih]

/-- A uniform per-window bound can be summed over all retained targets. -/
theorem covered_sum {α : Type*} [DecidableEq α] {b k : ℕ} (hb : 2 ≤ b) (hk : 16 ≤ k)
    (D : Finset α) (v : α → ℕ) (hD : ∀ i ∈ D, b ^ (k / 2) ≤ v i ∧ v i < b ^ k)
    (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) {M : ℝ} (hM : 0 ≤ M)
    (hlocal : ∀ X ∈ scales b k,
      (∑ i ∈ D.filter (fun i => v i ∈ GoldbachCenterWindows.centralWindow X), w i) ≤ M) :
    (∑ i ∈ D, w i) ≤ ((3 * (b * k) : ℕ) : ℝ) * M := by
  classical
  let F (X : ℕ) := D.filter (fun i => v i ∈ GoldbachCenterWindows.centralWindow X)
  have hsub : D ⊆ (scales b k).biUnion F := by
    intro i hi
    obtain ⟨X, hX, hiX⟩ := coverage hb hk (hD i hi).1 (hD i hi).2
    exact Finset.mem_biUnion.mpr ⟨X, hX, Finset.mem_filter.mpr ⟨hi, hiX⟩⟩
  calc
    _ ≤ ∑ i ∈ (scales b k).biUnion F, w i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw i)
    _ ≤ ∑ X ∈ scales b k, ∑ i ∈ F X, w i := sum_biUnion_le_nonneg _ F w hw
    _ ≤ ∑ _X ∈ scales b k, M := Finset.sum_le_sum hlocal
    _ = ((scales b k).card : ℝ) * M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast scales_card b k) hM

/-- Absorb the window count and the binomial mode denominator into a smaller exponential. -/
theorem polynomial_geometric_decay {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    ∃ A η : ℝ, 0 < A ∧ 0 < η ∧ ∀ k : ℕ, 200 ≤ k →
      ((k : ℝ) + 1) ^ 2 * a ^ (k / 100) ≤ A * Real.exp (-η * (k : ℝ)) := by
  let η := -(Real.log a) / 400
  have hlog : Real.log a < 0 := Real.log_neg ha ha₁
  have hη : 0 < η := by dsimp [η]; linarith
  refine ⟨8 / η ^ 2, η, by positivity, hη, ?_⟩
  intro k hk
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hm : (k : ℝ) ≤ 200 * ((k / 100 : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ 200 * (k / 100) by omega)
  have hgeom : a ^ (k / 100) ≤ Real.exp (-(2 * η) * (k : ℝ)) := by
    calc
      _ = Real.exp (((k / 100 : ℕ) : ℝ) * Real.log a) := by
        rw [Real.exp_nat_mul, Real.exp_log ha]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hp := mul_le_mul_of_nonpos_left hm hlog.le
        dsimp [η]
        nlinarith only [hp]
  have he : (η * (k : ℝ)) ^ 2 / (2 : ℝ) ≤ Real.exp (η * (k : ℝ)) := by
    simpa [show (2 : ℕ).factorial = 2 by decide] using
      Real.pow_div_factorial_le_exp (η * (k : ℝ)) (by positivity) 2
  have hpoly : ((k : ℝ) + 1) ^ 2 ≤ (8 / η ^ 2) * Real.exp (η * (k : ℝ)) := by
    calc
      _ ≤ (2 * (k : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = (8 / η ^ 2) * ((η * (k : ℝ)) ^ 2 / (2 : ℝ)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  calc
    _ ≤ ((8 / η ^ 2) * Real.exp (η * (k : ℝ))) * Real.exp (-(2 * η) * (k : ℝ)) :=
      mul_le_mul hpoly hgeom (by positivity) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add,
        show η * (k : ℝ) + -(2 * η) * (k : ℝ) = -η * (k : ℝ) by ring]

end DigitalSparseSliceDyadic


open Finset Filter MeasureTheory
open GoldbachSmoothWindow GoldbachWeightedException
open GoldbachPolynomialMinor205 (series wave scale representations)
open GoldbachMovingWindows (primeLog primeLog_energy)
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped BigOperators Topology

namespace DigitalSlicesMinor

noncomputable section

variable [GoldbachMajorCutoff]

abbrev minorRegion (X : ℕ) : Set ℝ :=
  (GoldbachNarrowMajor.arcs (4 * X) (cutoff X))ᶜ

theorem minorRegion_measurable (X : ℕ) : MeasurableSet (minorRegion X) :=
  (GoldbachEstermann.measurable_block_arcs (cutoff X) (4 * X)).compl

omit [GoldbachMajorCutoff] in
theorem primeSeries_continuous (X : ℕ) : Continuous (primeSeries X) := by
  unfold primeSeries series wave
  fun_prop

theorem primeSeries_l2 (X : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖primeSeries X t‖ ^ 2) ≤
      Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ) := by
  have hParseval := Conjectures.Goldbach.ContinuousParseval (4 * X) (primeWeight X)
  change (∫ t in (0 : ℝ)..1, ‖primeSeries X t‖ ^ 2) =
    ∑ k ∈ range (4 * X + 1), (primeWeight X k) ^ 2 at hParseval
  rw [hParseval]
  refine (sum_le_sum (g := fun k => (primeLog k) ^ 2) fun k _ => ?_).trans
    (primeLog_energy (4 * X))
  obtain ⟨hl, hu⟩ := weight_range ((k : ℝ) / (X : ℝ))
  have hw : (scaledWeight (X : ℝ) (k : ℝ)) ^ 2 ≤ 1 := by
    simpa only [scaledWeight, one_pow] using pow_le_pow_left₀ hl hu 2
  rw [primeWeight, mul_pow]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (sq_nonneg (primeLog k))

/-- The weighted full coefficient vanishes in the absence of a Goldbach pair.
This small wrapper follows the coefficient cancellation proof in BinaryShiftExceptionUnion. -/
theorem coefficients_cancel {X m : ℕ} (hm : representations m = 0) :
    majorCoefficient X m + minorCoefficient X m = 0 := by
  have hpairs (i j : ℕ) (he : i + j = m) : primeWeight X i * primeWeight X j = 0 := by
    have hn : ¬ (i.Prime ∧ j.Prime) := by
      intro h
      have hf : i ∈ (range (m + 1)).filter (fun p => p.Prime ∧ (m - p).Prime) := by
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), h.1, ?_⟩
        rw [show m - i = j by omega]
        exact h.2
      exact (Nat.ne_of_gt (card_pos.mpr ⟨i, hf⟩)) hm
    by_cases hi : i.Prime
    · have hj : ¬ j.Prime := fun h => hn ⟨hi, h⟩
      simp [primeWeight, primeLog, hj]
    · simp [primeWeight, primeLog, hi]
  have hz : (∫ t in (0 : ℝ)..1, integrand X m t) = 0 :=
    WindowBessel.ExceptionalCoefficients.zero_from_pairs (primeWeight X) m (4 * X) hpairs
  have hcont : Continuous (integrand X m) := by
    unfold integrand primeSeries series wave
    fun_prop
  rw [major_eq_indicator]
  exact (WindowBessel.ExceptionalCoefficients.indicator_integral_split
    (GoldbachEstermann.measurable_block_arcs (cutoff X) (4 * X))
    (hcont.intervalIntegrable 0 1)).trans hz

theorem variation_uniform :
    ∃ V : ℝ, 0 < V ∧ ∀ X : ℕ, 0 < X →
      GoldbachNarrowMajor.abelVariation X (2 * X - 1)
        (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ)) ≤ V := by
  obtain ⟨M, hM, hderiv⟩ := weight_derivative_bound 1
  refine ⟨1 + 2 * M, by linarith, ?_⟩
  intro X hX
  have hXR : 0 < (X : ℝ) := by exact_mod_cast hX
  have hLip (x y : ℝ) : |weight y - weight x| ≤ M * |y - x| := by
    have hb (t : ℝ) : ‖deriv weight t‖ ≤ M := by
      simpa only [iteratedDeriv_one] using hderiv t
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (weight_smooth (n := 1)).differentiable (by norm_num) t)
      (fun t _ => hb t) (Set.mem_univ x) (Set.mem_univ y)
  let w (j : ℕ) := scaledWeight (X : ℝ) (j : ℝ)
  have hdiff (j : ℕ) : |w (j + 1) - w j| ≤ M / (X : ℝ) := by
    have he : ((j + 1 : ℕ) : ℝ) / (X : ℝ) - (j : ℝ) / (X : ℝ) = 1 / (X : ℝ) := by
      push_cast
      rw [← sub_div]
      ring
    change |weight (((j + 1 : ℕ) : ℝ) / (X : ℝ)) - weight ((j : ℝ) / (X : ℝ))| ≤ _
    simpa only [he, abs_of_pos (one_div_pos.mpr hXR), mul_one_div] using
      hLip ((j : ℝ) / (X : ℝ)) (((j + 1 : ℕ) : ℝ) / (X : ℝ))
  let J := Ioc X (2 * X - 1 - 1)
  have hsub : J ⊆ range (2 * X) := by
    intro j hj
    have hj' := (mem_Ioc.mp hj).2
    exact mem_range.mpr (by omega)
  have hbound : ‖(w (2 * X - 1) : ℂ)‖ ≤ 1 := by
    obtain ⟨hl, hu⟩ := weight_range (((2 * X - 1 : ℕ) : ℝ) / (X : ℝ))
    change 0 ≤ w (2 * X - 1) at hl
    change w (2 * X - 1) ≤ 1 at hu
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl] using hu
  have hterm (j : ℕ) : ‖(w j : ℂ) - (w (j + 1) : ℂ)‖ = |w (j + 1) - w j| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  change ‖(w (2 * X - 1) : ℂ)‖ + ∑ j ∈ J, ‖(w j : ℂ) - (w (j + 1) : ℂ)‖ ≤ _
  refine add_le_add hbound ?_
  simp_rw [hterm]
  calc
    _ ≤ ∑ j ∈ range (2 * X), |w (j + 1) - w j| :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ _j ∈ range (2 * X), M / (X : ℝ) := sum_le_sum (fun j _ => hdiff j)
    _ = 2 * M := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      push_cast
      field_simp

omit [GoldbachMajorCutoff] in
set_option maxHeartbeats 1500000 in
theorem scale_le {n P : ℕ} (hn : 1 ≤ (n : ℝ))
    (hP : (n : ℝ) ^ (1/5 : ℝ) ≤ (P : ℝ)) :
    scale n P ≤ 2 * (n : ℝ) ^ (9/10 : ℝ) := by
  have hn0 := zero_lt_one.trans_le hn
  have hS : (n : ℝ) ^ (1/10 : ℝ) ≤ Real.sqrt P := by
    calc
      _ = Real.sqrt ((n : ℝ) ^ (1/5 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]
        norm_num
      _ ≤ Real.sqrt P := Real.sqrt_le_sqrt hP
  have hdiv : (n : ℝ) / (n : ℝ) ^ (1/10 : ℝ) = (n : ℝ) ^ (9/10 : ℝ) := by
    calc
      _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (1/10 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hn0]; norm_num
  unfold scale
  calc
    _ ≤ (n : ℝ) / (n : ℝ) ^ (1/10 : ℝ) + (n : ℝ) ^ (4/5 : ℝ) :=
      by exact add_le_add (div_le_div_of_nonneg_left hn0.le
        (Real.rpow_pos_of_pos hn0 _) hS) le_rfl
    _ = (n : ℝ) ^ (9/10 : ℝ) + (n : ℝ) ^ (4/5 : ℝ) := by rw [hdiv]
    _ ≤ 2 * (n : ℝ) ^ (9/10 : ℝ) := by
      rw [two_mul]
      have hp : (n : ℝ) ^ (4/5 : ℝ) ≤ (n : ℝ) ^ (9/10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      exact add_le_add le_rfl hp

theorem minor_sup :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∈ minorRegion X → ‖primeSeries X t‖ ≤ C * (X : ℝ) ^ (19/20 : ℝ) := by
  obtain ⟨V, hV, hvar⟩ := variation_uniform
  obtain ⟨N, hN⟩ := eventually_atTop.mp GoldbachNarrowMajor.weighted_minor_prefix
  obtain ⟨A, hA, hlog⟩ := GoldbachTwistedMellin.quartic_log_scale
    (e := 1/20) (by norm_num)
  refine ⟨V * 200000 * A * (4 : ℝ) ^ (19/20 : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N (2^200 : ℕ))] with X hX t ht hminor
  let n := 4 * X
  let P := cutoff X
  have hn : 2 ^ 200 ≤ n := ((le_max_right N _).trans hX).trans (by dsimp [n]; omega)
  have hnN : N ≤ n := ((le_max_left N _).trans hX).trans (by dsimp [n]; omega)
  have hX2 : 2 ≤ X := (by norm_num : 2 ≤ (2:ℕ)^200).trans ((le_max_right N _).trans hX)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
  have hn0 := zero_lt_one.trans_le hn1
  obtain ⟨hP, hlower, _, hPn, _⟩ := chosen_cutoff_bounds (X := X) hn
  have hPn' : P ≤ n := by change 2 * P ≤ n at hPn; omega
  have hpoint := hN n hnN P hP hPn' t ht hminor X (2 * X - 1)
    (by omega) (by dsimp [n]; omega) (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ))
  rw [primeSeries_eq_block (show 0 < X by omega)]
  refine hpoint.trans ?_
  have hL : (Real.log (n : ℝ)) ^ 4 ≤ A * (n : ℝ) ^ (1/20 : ℝ) := by
    exact (pow_le_pow_left₀ (Real.log_natCast_nonneg n) (GoldbachTwistedMellin.log_le_scale hn1) 4).trans (hlog n hn1)
  have hn_cast : (n : ℝ) = 4 * (X : ℝ) := by simp [n]
  calc
    _ ≤ V * (100000 * (A * (n : ℝ) ^ (1/20 : ℝ)) *
      (2 * (n : ℝ) ^ (9/10 : ℝ))) := by
        have hscale0 : 0 ≤ scale n P := by unfold scale; positivity
        exact mul_le_mul (hvar X (by omega))
          (mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) (scale_le hn1 hlower)
            hscale0 (by positivity)) (by positivity) hV.le
    _ = V * 200000 * A * (n : ℝ) ^ (19/20 : ℝ) := by
      calc
        _ = V * 200000 * A * ((n : ℝ) ^ (1/20 : ℝ) * (n : ℝ) ^ (9/10 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hn0]; norm_num
    _ = _ := by rw [hn_cast, Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)]; ring

/-- A threshold split pays for a sparse target using an ordinary high moment. -/
theorem interval_moment_split {A : Set ℝ} {P F : ℝ → ℂ}
    (hA : MeasurableSet A) (hP : Continuous P) (hF : Continuous F)
    {U W : ℝ} (_hU : 0 ≤ U) (hW : 0 < W) (d : ℕ)
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ A → ‖P t‖ ≤ U) :
    (∫ t in (0 : ℝ)..1, A.indicator (fun x => ‖P x‖ ^ 2 * ‖F x‖) t) ≤
      W * (∫ t in (0 : ℝ)..1, ‖P t‖ ^ 2) +
        (U ^ 2 / W ^ d) * (∫ t in (0 : ℝ)..1, ‖F t‖ ^ (d+1)) := by
  let p : ℝ → ℝ := fun t => W * ‖P t‖ ^ 2
  let f : ℝ → ℝ := fun t => (U ^ 2 / W ^ d) * ‖F t‖ ^ (d+1)
  have hp : Continuous p := continuous_const.mul (hP.norm.pow 2)
  have hf : Continuous f := continuous_const.mul (hF.norm.pow (d+1))
  have hleft : IntervalIntegrable (A.indicator (fun x => ‖P x‖ ^ 2 * ‖F x‖))
      volume 0 1 := by
    have hx := ((hP.norm.pow 2).mul hF.norm).intervalIntegrable (μ := volume) 0 1
    exact ⟨hx.1.indicator hA, hx.2.indicator hA⟩
  have heq : (∫ t in (0 : ℝ)..1, (p + f) t) =
      W * (∫ t in (0 : ℝ)..1, ‖P t‖ ^ 2) +
        (U ^ 2 / W ^ d) * (∫ t in (0 : ℝ)..1, ‖F t‖ ^ (d+1)) := by
    change (∫ t in (0 : ℝ)..1, p t + f t) = _
    rw [intervalIntegral.integral_add (hp.intervalIntegrable 0 1) (hf.intervalIntegrable 0 1)]
    simp only [p, f, intervalIntegral.integral_const_mul]
  rw [← heq]
  apply intervalIntegral.integral_mono_on zero_le_one hleft ((hp.add hf).intervalIntegrable 0 1)
  intro t ht
  have hp0 : 0 ≤ p t := by dsimp [p]; positivity
  have hf0 : 0 ≤ f t := by dsimp [f]; positivity
  change A.indicator (fun x => ‖P x‖ ^ 2 * ‖F x‖) t ≤ p t + f t
  by_cases htA : t ∈ A
  · rw [Set.indicator_of_mem htA]
    by_cases hsmall : ‖F t‖ ≤ W
    · refine le_add_of_le_of_nonneg ?_ hf0
      dsimp [p]
      rw [mul_comm W]
      exact mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
    · have hWpow := pow_pos hW d
      have hFscale : ‖F t‖ ≤ ‖F t‖ ^ (d+1) / W ^ d := by
        apply (le_div_iff₀ hWpow).mpr
        rw [pow_succ, mul_comm ‖F t‖]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hW.le (le_of_lt (lt_of_not_ge hsmall)) d) (norm_nonneg _)
      refine le_add_of_nonneg_of_le hp0 ?_
      calc
        _ ≤ U ^ 2 * (‖F t‖ ^ (d+1) / W ^ d) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hsup t ht htA) 2)
            hFscale (norm_nonneg _) (sq_nonneg _)
        _ = f t := by dsimp [f]; ring
  · rw [Set.indicator_of_notMem htA]
    exact add_nonneg hp0 hf0

/-- Because the major real part is positive and the full Goldbach
coefficient vanishes, no independent phase choices are needed. -/
theorem weighted_sum_minor_bound {ι : Type*} (X : ℕ) (T : Finset ι) (n : ι → ℕ) (w : ι → ℝ)
    (hw : ∀ m ∈ T, 0 ≤ w m) (c : ℝ)
    (hrep : ∀ m ∈ T, representations (n m) = 0)
    (hfloor : ∀ m ∈ T, c * (X : ℝ) ≤ (majorCoefficient X (n m)).re) :
    let F := fun t : ℝ => ∑ m ∈ T, (w m : ℂ) * wave (-((n m : ℕ) : ℝ) * t)
    (c * (X : ℝ)) * (∑ m ∈ T, w m) ≤
      ∫ t in (0 : ℝ)..1, (minorRegion X).indicator
        (fun x => ‖primeSeries X x‖ ^ 2 * ‖F x‖) t := by
  intro F
  let A := minorRegion X
  let G : ℝ → ℂ := A.indicator (fun t => (primeSeries X t)^2 * F t)
  let H : ℝ → ℝ := A.indicator (fun t => ‖primeSeries X t‖ ^ 2 * ‖F t‖)
  let K : ℂ := ∑ m ∈ T, (w m : ℂ) * minorCoefficient X (n m)
  have hA : MeasurableSet A := minorRegion_measurable X
  have hP := primeSeries_continuous X
  have hF : Continuous F := by dsimp [F]; unfold wave; fun_prop
  have hreal :
      -K.re = ∑ m ∈ T, w m * (-(minorCoefficient X (n m)).re) := by
    simp only [K, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← sum_neg_distrib]
    apply sum_congr rfl
    intro m hm
    ring
  have hterm (m : ι) (hm : m ∈ T) : c * (X : ℝ) ≤ -(minorCoefficient X (n m)).re := by
    have he := congrArg Complex.re (coefficients_cancel (X := X) (hrep m hm))
    simp only [Complex.add_re, Complex.zero_re] at he
    linarith only [he, hfloor m hm]
  have hleft : (c * (X : ℝ)) * (∑ m ∈ T, w m) ≤ -K.re := by
    rw [hreal, mul_sum]
    exact sum_le_sum (fun m hm => by
      rw [mul_comm (c * (X : ℝ))]
      exact mul_le_mul_of_nonneg_left (hterm m hm) (hw m hm))
  have hIntTerm (m : ι) : IntervalIntegrable (A.indicator (integrand X (n m)))
      volume 0 1 := by
    have hc : Continuous (integrand X (n m)) := by unfold integrand primeSeries series wave; fun_prop
    have hi := hc.intervalIntegrable (μ := volume) (0 : ℝ) 1
    exact ⟨hi.1.indicator hA, hi.2.indicator hA⟩
  have hK : K = ∫ t in (0 : ℝ)..1, G t := by
    calc
      _ = ∑ m ∈ T, (∫ t in (0 : ℝ)..1,
          (w m : ℂ) * (A.indicator (integrand X (n m))) t) := by
        simp only [K, minorCoefficient, A, minorRegion, intervalIntegral.integral_const_mul]
      _ = ∫ t in (0 : ℝ)..1, ∑ m ∈ T,
          (w m : ℂ) * (A.indicator (integrand X (n m))) t := by
        rw [intervalIntegral.integral_finsetSum (fun m _ => (hIntTerm m).const_mul (w m : ℂ))]
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro t _
        by_cases ht : t ∈ A
        · simp only [G, Set.indicator_of_mem ht, integrand, F, mul_sum]
          apply sum_congr rfl
          intro m hm
          ring
        · simp [G, ht]
  have hHInt : IntervalIntegrable H volume 0 1 := by
    have hi := ((hP.norm.pow 2).mul hF.norm).intervalIntegrable (μ := volume) (0 : ℝ) 1
    exact ⟨hi.1.indicator hA, hi.2.indicator hA⟩
  have hNorm : ‖∫ t in (0 : ℝ)..1, G t‖ ≤ ∫ t in (0 : ℝ)..1, H t :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t _ => by
        by_cases ht : t ∈ A <;> simp [G, H, ht, norm_pow]) hHInt
  calc
    _ ≤ -K.re := hleft
    _ ≤ ‖K‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    _ ≤ _ := by rw [hK]; exact hNorm

set_option maxHeartbeats 1500000 in
theorem weighted_sum_moment_bound {ι : Type*} (X : ℕ) (T : Finset ι) (n : ι → ℕ) (w : ι → ℝ)
    (hw : ∀ m ∈ T, 0 ≤ w m) (c : ℝ)
    (hrep : ∀ m ∈ T, representations (n m) = 0)
    (hfloor : ∀ m ∈ T, c * (X : ℝ) ≤ (majorCoefficient X (n m)).re)
    {U W : ℝ} (hU : 0 ≤ U) (hW : 0 < W) (d : ℕ)
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ minorRegion X → ‖primeSeries X t‖ ≤ U) :
    let F := fun t : ℝ => ∑ m ∈ T, (w m : ℂ) * wave (-((n m : ℕ) : ℝ) * t)
    (c * (X : ℝ)) * (∑ m ∈ T, w m) ≤
      W * (Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ)) +
        (U ^ 2 / W ^ d) * (∫ t in (0 : ℝ)..1, ‖F t‖ ^ (d+1)) := by
  intro F
  have hF : Continuous F := by dsimp [F]; unfold wave; fun_prop
  refine (weighted_sum_minor_bound X T n w hw c hrep hfloor).trans ?_
  refine (interval_moment_split (minorRegion_measurable X) (primeSeries_continuous X) hF
    hU hW d hsup).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (primeSeries_l2 X) hW.le) le_rfl

set_option maxHeartbeats 1500000 in
/-- A high moment estimated at the ambient digital scale gives a relative
power saving in the exact bad weight at every smaller central prime scale. -/
theorem minor_bad_mass {ι : Type*} {s : ℕ} (hs : 0 < s) {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (Q : ℝ) (T : Finset ι) (n : ι → ℕ) (w : ι → ℝ), (X : ℝ) ≤ Q →
      (∀ i ∈ T, 0 ≤ w i) → (∀ i ∈ T, representations (n i) = 0) →
      (∀ i ∈ T, c * (X : ℝ) ≤ (majorCoefficient X (n i)).re) →
      (∫ t in (0 : ℝ)..1,
        ‖∑ i ∈ T, (w i : ℂ) * wave (-((n i : ℕ) : ℝ) * t)‖ ^ (2*s)) ≤
        Q ^ (-39/40 : ℝ) →
      (∑ i ∈ T, w i) ≤ D * (X : ℝ) ^ (-(1 / (160 * (s : ℝ)))) := by
  obtain ⟨A, hA, hSup⟩ := minor_sup
  let loss : ℝ := 1 / (160 * (s : ℝ))
  let d := 2 * s - 1
  let K : ℝ := 4 * Real.log 4 * (4 : ℝ)^loss / loss
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
  have hs1 : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hloss : 0 < loss := by dsimp [loss]; positivity
  have hlossle : loss ≤ (1/160 : ℝ) := by
    dsimp [loss]
    apply (div_le_iff₀ (by positivity : 0 < 160 * (s : ℝ))).mpr
    linarith only [hs1]
  have hd : (d : ℝ) ≤ 2 * (s : ℝ) := by
    exact_mod_cast (show d ≤ 2 * s by dsimp [d]; omega)
  have hd' : d + 1 = 2 * s := by dsimp [d]; omega
  have hDscale : 2 * loss * (d : ℝ) ≤ 1/40 := by
    calc
      _ ≤ 2 * loss * (2 * (s : ℝ)) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by dsimp [loss]; field_simp <;> ring
  have hexpo : (19/10 : ℝ) - (-(2*loss)*(d : ℝ)) + (-39/40) ≤ 1 - loss := by
    nlinarith only [hlossle, hDscale]
  have hK : 0 < K := by
    have hlog4 := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    dsimp [K]
    positivity
  refine ⟨(K + A^2)/c, by positivity, ?_⟩
  filter_upwards [hSup, eventually_ge_atTop (1 : ℕ)] with X hSup hX Q T n w hQ hw hrep hfloor hmoment
  let x : ℝ := X
  let U := A * x^(19/20 : ℝ)
  let W := x^(-(2*loss))
  let F := fun t : ℝ => ∑ i ∈ T, (w i : ℂ) * wave (-((n i : ℕ) : ℝ) * t)
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hW : 0 < W := Real.rpow_pos_of_pos hx0 _
  have hn : ((4 * X : ℕ) : ℝ) = 4 * x := by simp [x]
  have hbound := weighted_sum_moment_bound X T n w hw c hrep hfloor hU hW d hSup
  change (c*x) * (∑ i ∈ T, w i) ≤
    W * (Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ)) +
      U^2 / W^d * (∫ t in (0 : ℝ)..1, ‖F t‖^(d+1)) at hbound
  have hm : (∫ t in (0 : ℝ)..1, ‖F t‖^(d+1)) ≤ x^(-39/40 : ℝ) := by
    rw [hd']
    exact hmoment.trans (Real.rpow_le_rpow_of_nonpos hx0 hQ (by norm_num))
  have hlog : Real.log (4 * x) ≤ (4*x)^loss / loss :=
    Real.log_le_rpow_div (by positivity) hloss
  have hsmall : W * (Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ)) ≤
      K*x*x^(-loss) := by
    rw [hn]
    calc
      _ ≤ W * (Real.log 4 * (4*x) * ((4*x)^loss / loss)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) hW.le
      _ = K*x*(x^(-(2*loss))*x^loss) := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) hx0.le]
        dsimp [K,W]
        ring
      _ = _ := by rw [← Real.rpow_add hx0, show -(2*loss)+loss = -loss by ring]
  have hU2 : U^2 = A^2*x^(19/10 : ℝ) := by
    dsimp [U]
    rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
    norm_num
  have hWd : W^d = x^(-(2*loss)*(d : ℝ)) := by
    dsimp [W]
    rw [← Real.rpow_mul_natCast hx0.le]
  have hlarge : U^2 / W^d * (∫ t in (0 : ℝ)..1, ‖F t‖^(d+1)) ≤
      A^2 * (x*x^(-loss)) := by
    calc
      _ ≤ U^2 / W^d * x^(-39/40 : ℝ) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = A^2 * ((x^(19/10 : ℝ) / x^(-(2*loss)*(d : ℝ))) * x^(-39/40 : ℝ)) := by
        rw [hU2, hWd, mul_div_assoc, mul_assoc]
      _ = A^2 * x^((19/10 : ℝ) - (-(2*loss)*(d : ℝ)) + (-39/40)) := by
        rw [← Real.rpow_sub hx0, ← Real.rpow_add hx0]
      _ ≤ A^2 * x^(1-loss) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hexpo) (sq_nonneg _)
      _ = _ := by rw [show 1-loss = 1+(-loss) by ring, Real.rpow_add hx0, Real.rpow_one]
  change (∑ i ∈ T, w i) ≤ ((K+A^2)/c)*x^(-loss)
  refine le_of_mul_le_mul_left ?_ (mul_pos hc hx0)
  calc
    _ ≤ K*x*x^(-loss) + A^2*(x*x^(-loss)) := hbound.trans (add_le_add hsmall hlarge)
    _ = (c*x) * (((K+A^2)/c)*x^(-loss)) := by field_simp [hc.ne'] <;> ring

end
end DigitalSlicesMinor

open GoldbachPolynomialMinor205 (wave)
open scoped ComplexConjugate

private theorem mirrorMaskedMoment {ι : Type*} [Fintype ι] (G : Finset ι)
    (v : ι → ℕ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖∑ i ∈ G, (w i : ℂ) * wave (-(v i : ℝ) * t)‖ ^ (2 * s)) ≤
      ∫ t in (0 : ℝ)..1, ‖digitalWeightedFourier (fun i => (v i : ℤ)) w t‖ ^ (2 * s) := by
  classical
  let u : ι → ℝ := fun i => if i ∈ G then w i else 0
  have h0 (i : ι) : 0 ≤ u i := by
    by_cases hi : i ∈ G <;> simp [u, hi, hw i]
  have hle (i : ι) : u i ≤ w i := by
    by_cases hi : i ∈ G <;> simp [u, hi, hw i]
  have he (t : ℝ) :
      (∑ i ∈ G, (w i : ℂ) * wave (-(v i : ℝ) * t)) =
        conj (digitalWeightedFourier (fun i => (v i : ℤ)) u t) := by
    have ht : (univ : Finset ι).filter (fun i => i ∈ G) = G := by
      ext i
      simp
    rw [← ht, Finset.sum_filter, digitalWeightedFourier, map_sum]
    apply sum_congr rfl
    intro i _
    simp only [map_mul, Complex.conj_ofReal, GoldbachTripleMomentCharacter.eneg,
      Int.cast_natCast]
    by_cases hi : i ∈ G
    · simp [hi, u, GoldbachPolynomialMinor205.wave, GoldbachTripleMomentCharacter.E]
    · simp [hi, u]
  simp_rw [he, Complex.norm_conj]
  exact digitalWeightedMomentMonotone (fun i => (v i : ℤ)) u w h0 hle s

open Finset Filter MeasureTheory TwoOrbitPerturb
open GoldbachPolynomialMinor205 (wave representations)
open GoldbachSignedPairs GoldbachWeightedException
open scoped Classical

namespace RecoveredSparseGlobal

private def bad (n : ℕ) : Prop :=
  Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

private theorem representations_eq_zero {n : ℕ} (h : bad n) : representations n = 0 := by
  unfold representations
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hr, hp, hq⟩ := mem_filter.mp hp
  have hp' : p ≤ n := Nat.le_of_lt_succ (mem_range.mp hr)
  exact h.2 ⟨p,n-p,hp,hq,by omega⟩

private theorem sum_as_subtype {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (U G : Finset α) (hG : G ⊆ U) (f : α → β) :
    (∑ i ∈ (univ : Finset ↥U).filter (fun i => i.val ∈ G), f i.val) = ∑ i ∈ G, f i := by
  classical
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i hi
    exact (mem_filter.mp hi).2
  · intro i _ j _ h
    exact Subtype.ext h
  · intro i hi
    exact ⟨⟨i,hG hi⟩,by simp [hi],rfl⟩
  · intro i _
    rfl

private theorem masked_integral_bound {b k s : ℕ} {θ : ℝ}
    (G : Finset (Finset ℕ)) (hG : G ⊆ (range k).powerset)
    (hθ₁ : 1/4 ≤ θ) (hθ₂ : θ ≤ 3/4) :
    (∫ t in (0:ℝ)..1,
      ‖∑ W ∈ G, (probWU (fun _ => θ) (range k) W : ℂ) * wave (-(digitalWord b W:ℝ)*t)‖^(2*s)) ≤
      ∫ t in (0:ℝ)..1,
        ‖digitalWeightedFourier
          (fun W : ↥((range k).powerset) => (digitalWord b W.val:ℤ))
          (fun W => probWU (fun _ => θ) (range k) W.val) t‖^(2*s) := by
  classical
  let U := (range k).powerset
  let J := (univ : Finset ↥U).filter (fun i => i.val ∈ G)
  have hw (i : ↥U) : 0 ≤ probWU (fun _ => θ) (range k) i.val :=
    probWU_nonneg _ (fun _ => by linarith) (fun _ => by linarith) _ _
  simp_rw [← sum_as_subtype U G hG]
  exact mirrorMaskedMoment J (fun i => digitalWord b i.val)
    (fun i => probWU (fun _ => θ) (range k) i.val) hw s

set_option maxHeartbeats 3500000 in
theorem digital_bad_mass_power {b : ℕ} (hb : 2 ≤ b) :
    ∃ A η : ℝ, 0 < A ∧ 0 < η ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∀ θ : ℝ, 1/4 ≤ θ → θ ≤ 3/4 →
      (∑ W ∈ (range k).powerset.filter (fun W => bad (digitalWord b W)),
        probWU (fun _ => θ) (range k) W) ≤ A*(b:ℝ)^(-η*(k:ℝ)) := by
  classical
  obtain ⟨cut,L,H,N,c,hH,hc,hNevent,hFloorEvent⟩ := MovingRecoveredMajor.actual_major_floor
  letI : GoldbachMajorCutoff := cut
  obtain ⟨s,hs,hFull⟩ := digitalFullMeasureHighMoment b hb (1/40) (by norm_num)
  obtain ⟨D,hD,hMinorEvent⟩ := DigitalSlicesMinor.minor_bad_mass (ι := Finset ℕ) hs hc
  have hHCut :
      ∀ᶠ X : ℕ in atTop, (H:ℝ)*(X:ℝ)^(-(61/400):ℝ) ≤ 1 :=
    GoldbachSignedPairs.eventually_const_mul_neg_power_le (by norm_num) (by norm_num) (H:ℝ)
  obtain ⟨X₀,hEvents⟩ :=
    eventually_atTop.mp (hHCut.and (hNevent.and (hFloorEvent.and hMinorEvent)))
  let γ := 1 / (160 * (s:ℝ))
  let ρ := (2:ℝ)^(-20*γ)
  let a := max (3/4:ℝ) ρ
  let M := (2:ℝ)^N + D
  let P := 1 + 3*(b:ℝ)*M
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb1 : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ < 1 := by
    dsimp [ρ]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ha₁ : a < 1 := max_lt (by norm_num) hρ₁
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hlog : 0 < Real.log (b:ℝ) := Real.log_pos hb1
  obtain ⟨A₀,ζ,hA₀,hζ,hDecay⟩ := DigitalSparseSliceDyadic.polynomial_geometric_decay ha ha₁
  refine ⟨P*A₀,ζ/Real.log (b:ℝ),mul_pos hP hA₀,div_pos hζ hlog,
    200 + 16*X₀,?_⟩
  intro k hk θ hθ₁ hθ₂
  let ℓ := k/100
  let U := (range k).powerset
  let v := digitalWord b
  let w := probWU (fun _ => θ) (range k)
  let B := U.filter (fun W => bad (v W))
  let high := B.filter (fun W => b^(k/2) ≤ v W)
  let low := B.filter (fun W => ¬ b^(k/2) ≤ v W)
  have hk16 : 16 ≤ k := by omega
  have hw (W : Finset ℕ) : 0 ≤ w W :=
    probWU_nonneg _ (fun _ => by linarith) (fun _ => by linarith) _ _
  have hLow : (∑ W ∈ low, w W) ≤ a^ℓ := by
    have hsub : low ⊆ U.filter (fun W => v W < b^(k/2)) := by
      intro W hW
      obtain ⟨hB,hsmall⟩ := mem_filter.mp hW
      exact mem_filter.mpr ⟨(mem_filter.mp hB).1,lt_of_not_ge hsmall⟩
    calc
      _ ≤ ∑ W ∈ U.filter (fun W => v W < b^(k/2)), w W :=
        sum_le_sum_of_subset_of_nonneg hsub (fun W _ _ => hw W)
      _ ≤ (3/4:ℝ)^(k-k/2) := digitalWordSmallMass hb (by omega) hθ₁ hθ₂
      _ ≤ (3/4:ℝ)^ℓ := pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (show ℓ ≤ k-k/2 by dsimp [ℓ]; omega)
      _ ≤ a^ℓ := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _
  have hHigh (W : Finset ℕ) (hW : W ∈ high) : b^(k/2) ≤ v W ∧ v W < b^k := by
    obtain ⟨hB,hlo⟩ := mem_filter.mp hW
    exact ⟨hlo,(digitalWordDecode hb (mem_powerset.mp (mem_filter.mp hB).1)).1⟩
  have hLocal (X : ℕ) (hX : X ∈ DigitalSparseSliceDyadic.scales b k) :
      (∑ W ∈ high.filter (fun W => v W ∈ GoldbachCenterWindows.centralWindow X), w W)
        ≤ M*a^ℓ := by
    let F := high.filter (fun W => v W ∈ GoldbachCenterWindows.centralWindow X)
    let S := cappedGlobalModes X L
    let key := fun W => divisorClass S globalLevel H (v W)
    let large (W : Finset ℕ) : Prop :=
      (X:ℝ)^(81/400:ℝ) < (((key W).lcm globalLevel : ℕ):ℝ)
    let G := F.filter (fun W => ¬ large W)
    obtain ⟨hHC,hN,hFloor,hMinor⟩ :=
      hEvents X (DigitalSparseSliceDyadic.scale_ge_of_large_k hb hk16 (by omega) hX)
    have hscale : b^(20*ℓ) ≤ X := DigitalSparseSliceDyadic.suffix_power_le_scale hb hk16 hX
    have hFU : F ⊆ U := by
      intro W hW
      exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hW).1).1).1
    have hscale0 : 0 < b^(20*ℓ) := pow_pos (by omega) _
    have hXpos : (0:ℝ) < X := by exact_mod_cast hscale0.trans_le hscale
    have hCut := digitalSuffixCutoff hXpos
      (DigitalSparseSliceDyadic.suffix_le_real_scale hb hk16 hX) hHC
    have hLarge : (∑ W ∈ F.filter large, w W) ≤ (2:ℝ)^N * (3/4:ℝ)^ℓ := by
      have hSub : F.filter large ⊆ U.filter large := by
        intro W hW
        obtain ⟨hF,hBig⟩ := mem_filter.mp hW
        exact mem_filter.mpr ⟨hFU hF,hBig⟩
      refine (sum_le_sum_of_subset_of_nonneg hSub (fun W _ _ => hw W)).trans ?_
      exact digitalWordLargeDivisorClassMass S globalLevel hN hb
        (show ℓ ≤ k by dsimp [ℓ]; omega) hH hCut hθ₁ hθ₂
    have hData (W : Finset ℕ) (hW : W ∈ G) :
        bad (v W) ∧ v W ∈ GoldbachCenterWindows.centralWindow X ∧ ¬ large W := by
      obtain ⟨hF,hg⟩ := mem_filter.mp hW
      obtain ⟨hHigh,hcW⟩ := mem_filter.mp hF
      have hB := (mem_filter.mp hHigh).1
      exact ⟨(mem_filter.mp hB).2,hcW,hg⟩
    have hMoment := (masked_integral_bound G
      (fun W hW => hFU (mem_filter.mp hW).1) hθ₁ hθ₂).trans (hFull k θ hθ₁ hθ₂)
    have hMomentEq :
        (b:ℝ)^((-1+1/40)*(k:ℝ)) = ((b:ℝ)^k)^(-39/40:ℝ) := by
      rw [← Real.rpow_natCast_mul hb0.le]
      congr 1
      ring
    rw [hMomentEq] at hMoment
    have hXb : (X:ℝ) ≤ (b:ℝ)^k := by
      exact_mod_cast (DigitalSparseSliceDyadic.scale_bounds hb hk16 hX).2
    have hGood := hMinor ((b:ℝ)^k) G v w hXb (fun W _ => hw W)
      (fun W hW => representations_eq_zero (hData W hW).1)
      (fun W hW => hFloor (v W) (hData W hW).2.1 (hData W hW).1.1
        (le_of_not_gt (hData W hW).2.2)) hMoment
    have hGeometric := DigitalSparseSliceDyadic.negative_power_le_geometric hb hk16 hX hγ.le
    change (∑ W ∈ F, w W) ≤ M*a^ℓ
    rw [← Finset.sum_filter_add_sum_filter_not F large w]
    calc
      _ ≤ (2:ℝ)^N*(3/4:ℝ)^ℓ + D*ρ^ℓ :=
        by exact add_le_add hLarge (hGood.trans (mul_le_mul_of_nonneg_left hGeometric hD.le))
      _ ≤ (2:ℝ)^N*a^ℓ + D*a^ℓ := add_le_add
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _) (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ (le_max_right _ _) _) hD.le)
      _ = _ := by dsimp [M]; ring
  have hUpper :=
    DigitalSparseSliceDyadic.covered_sum hb hk16 high v hHigh w hw
      (mul_nonneg hM (pow_nonneg ha.le _)) hLocal
  have hPcoef : 1 + (3*(b:ℝ)*(k:ℝ))*M ≤ P*((k:ℝ)+1)^2 := by
    have h₁ : (1:ℝ) ≤ ((k:ℝ)+1)^2 := by nlinarith [show (0:ℝ) ≤ k by positivity, sq_nonneg (k:ℝ)]
    have h₂ : (k:ℝ) ≤ ((k:ℝ)+1)^2 := by nlinarith [show (0:ℝ) ≤ k by positivity, sq_nonneg (k:ℝ)]
    calc
      _ = 1 + (3*(b:ℝ)*M)*(k:ℝ) := by ring
      _ ≤ ((k:ℝ)+1)^2 + (3*(b:ℝ)*M)*((k:ℝ)+1)^2 :=
        by exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))
      _ = _ := by dsimp [P]; ring
  have hExp : Real.exp (-ζ*(k:ℝ)) = (b:ℝ)^(-(ζ/Real.log (b:ℝ))*(k:ℝ)) := by
    rw [Real.rpow_def_of_pos hb0]
    congr 1
    field_simp [hlog.ne']
  change (∑ W ∈ B, w W) ≤ P*A₀*(b:ℝ)^(-(ζ/Real.log (b:ℝ))*(k:ℝ))
  calc
    _ = (∑ W ∈ high, w W) + (∑ W ∈ low, w W) :=
      (Finset.sum_filter_add_sum_filter_not B (fun W => b^(k/2) ≤ v W) w).symm
    _ ≤ ((3*(b*k):ℕ):ℝ)*(M*a^ℓ) + a^ℓ := add_le_add hUpper hLow
    _ = (1+(3*(b:ℝ)*(k:ℝ))*M)*a^ℓ := by push_cast; ring
    _ ≤ P*((k:ℝ)+1)^2*a^ℓ := mul_le_mul_of_nonneg_right hPcoef (pow_nonneg ha.le _)
    _ = P*(((k:ℝ)+1)^2*a^ℓ) := by ring
    _ ≤ P*(A₀*Real.exp (-ζ*(k:ℝ))) :=
      mul_le_mul_of_nonneg_left (hDecay k (by omega)) hP.le
    _ = _ := by rw [hExp,mul_assoc]

end RecoveredSparseGlobal

open Finset
open scoped Classical BigOperators

namespace GoldbachSparseUpperThird

private noncomputable def upperThird (b k j : ℕ) : Finset ℕ :=
  (GoldbachSparseRecovery.digitalSlice b k j).filter (fun n => b^k/3 ≤ n)

private theorem leading_mask_subset {n : ℕ} {A : Finset ℕ} (hA : A ⊆ range n) :
    insert n A ⊆ range (n+1) := by
  intro i hi
  rcases mem_insert.mp hi with he | hi
  · rw [he]
    exact mem_range.mpr (Nat.lt_succ_self n)
  · exact mem_range.mpr ((mem_range.mp (hA hi)).trans (Nat.lt_succ_self n))

/-- A leading one reaches the upper third in bases two and three. -/
private theorem leading_count {b n m : ℕ} (hb : 2 ≤ b) (hb₃ : b ≤ 3) :
    n.choose m ≤ (upperThird b (n+1) (m+1)).card := by
  classical
  let W := (range n).powersetCard m
  let embed (A : Finset ℕ) := digitalWord b (insert n A)
  have hImage : Set.MapsTo embed (W : Set (Finset ℕ))
      (upperThird b (n+1) (m+1) : Set ℕ) := by
    intro A hA
    obtain ⟨hAs,hAc⟩ := mem_powersetCard.mp hA
    have hnA : n ∉ A := fun hnA => (Nat.lt_irrefl n) (mem_range.mp (hAs hnA))
    have hA' : insert n A ∈ (range (n+1)).powersetCard (m+1) := by
      refine mem_powersetCard.mpr ⟨leading_mask_subset hAs,?_⟩
      rw [card_insert_of_notMem hnA, hAc]
    have hWord : embed A ∈ GoldbachSparseRecovery.digitalSlice b (n+1) (m+1) := by
      rw [← GoldbachSparseRecovery.slice_image hb]
      exact mem_image.mpr ⟨insert n A,hA',rfl⟩
    have hTop : b^(n+1)/3 ≤ b^n := by
      apply Nat.div_le_of_le_mul
      rw [pow_succ, mul_comm 3]
      exact Nat.mul_le_mul_left _ hb₃
    have hLead : b^n ≤ embed A := by
      unfold embed digitalWord
      exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)
    exact mem_filter.mpr ⟨hWord,hTop.trans hLead⟩
  have hInj : Set.InjOn embed (W : Set (Finset ℕ)) := by
    intro A hA B hB hEq
    have hAs := (mem_powersetCard.mp hA).1
    have hBs := (mem_powersetCard.mp hB).1
    have hnA : n ∉ A := fun hnA => (Nat.lt_irrefl n) (mem_range.mp (hAs hnA))
    have hnB : n ∉ B := fun hnB => (Nat.lt_irrefl n) (mem_range.mp (hBs hnB))
    have hIns : insert n A = insert n B :=
      digitalWordInject hb (leading_mask_subset hAs) (leading_mask_subset hBs) hEq
    simpa only [erase_insert hnA,erase_insert hnB] using
      congrArg (fun T : Finset ℕ => T.erase n) hIns
  calc
    _ = W.card := by simp [W]
    _ ≤ _ := Finset.card_le_card_of_injOn embed hImage hInj

private theorem full_card_le_four_upper {b k j : ℕ} (hb : 2 ≤ b) (hb₃ : b ≤ 3)
    (hk : 0 < k) (hkj : k ≤ 4*j) :
    (GoldbachSparseRecovery.digitalSlice b k j).card ≤ 4*(upperThird b k j).card := by
  have hj : 0 < j := by omega
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, k = n+1 := ⟨k-1,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, j = m+1 := ⟨j-1,by omega⟩
  let T := GoldbachSparseRecovery.digitalSlice b (n+1) (m+1)
  let U := upperThird b (n+1) (m+1)
  have hLead : n.choose m ≤ U.card := leading_count hb hb₃
  have hCard : T.card = (n+1).choose (m+1) := GoldbachSparseRecovery.slice_card hb
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1 by omega)
  calc
    (n+1)*T.card ≤ (4*(m+1))*T.card := Nat.mul_le_mul_right _ hkj
    _ = 4*((n+1)*n.choose m) := by
      rw [hCard, Nat.add_one_mul_choose_eq]
      ring
    _ ≤ 4*((n+1)*U.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hLead)
    _ = (n+1)*(4*U.card) := by ring

/-- In base at least four, a missing one prevents reaching the upper third. -/
private theorem upper_empty {b k j : ℕ} (hb₄ : 4 ≤ b) (hk : 0 < k)
    (hjk : 4*j ≤ 3*k) : upperThird b k j = ∅ := by
  classical
  have hb : 2 ≤ b := by omega
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hnSlice,hnThird⟩ := mem_filter.mp hn
  rw [← GoldbachSparseRecovery.slice_image hb] at hnSlice
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hnSlice
  obtain ⟨hAs,hAc⟩ := mem_powersetCard.mp hA
  have hMissing : ∃ i ∈ range k, i ∉ A := by
    by_contra! h
    have hCard := card_le_card (show range k ⊆ A from fun i hi => h i hi)
    rw [card_range,hAc] at hCard
    omega
  obtain ⟨i,hi,hiA⟩ := hMissing
  let W := ∑ i ∈ range k, b^i
  have hWord : digitalWord b A < W := by
    exact sum_lt_sum_of_subset hAs hi hiA (pow_pos (by omega) _) (fun _ _ _ => Nat.zero_le _)
  have hb₁ : (b-1)+1=b := Nat.sub_add_cancel (by omega)
  have hGeom : W*(b-1)+1 = b^k := by
    simpa only [hb₁,W] using (geom_sum_mul_add (b-1) k)
  have hThree : (digitalWord b A + 1)*3 ≤ b^k := calc
    _ ≤ W*3 := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hWord)
    _ ≤ W*(b-1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by omega
  have hStrict : digitalWord b A + 1 ≤ b^k/3 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (3:ℕ))).mpr hThree
  omega

end GoldbachSparseUpperThird

open GoldbachSparseUpperThird

set_option maxHeartbeats 900000 in
theorem Conjectures.Cuts.Task74faedc16f0f984555f1694b : ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∀ (x5 x6 : ℕ), x5 ≤ (4 : ℕ) * x6 → (4 : ℕ) * x6 ≤ (3 : ℕ) * x5 → ↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x5 / (3 : ℕ)) (x1 ^ x5) | (∀ x10 < x5, x9 / x1 ^ x10 % x1 ≤ (1 : ℕ)) ∧ {x10 ∈ Finset.range x5 | x9 / x1 ^ x10 % x1 = (1 : ℕ)}.card = x6} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x4 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x5 / (3 : ℕ)) (x1 ^ x5) | (∀ x10 < x5, x9 / x1 ^ x10 % x1 ≤ (1 : ℕ)) ∧ {x10 ∈ Finset.range x5 | x9 / x1 ^ x10 % x1 = (1 : ℕ)}.card = x6}.card) ^ ((1 : ℝ) - x3) := by
  classical
  intro b hb
  obtain ⟨A,η,hA,hη,K,hMass⟩ := RecoveredSparseGlobal.digital_bad_mass_power hb
  obtain ⟨δ,C,hδ₀,hδ₁,hC,hFull⟩ :=
    GoldbachSparseRecovery.digitalSliceCardBound b hb RecoveredSparseGlobal.bad A η hA hη K hMass
  refine ⟨δ,max 1 (4*C),hδ₀,hδ₁,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro k j hlow hhigh
  let S := (Finset.Ico (b^k/3) (b^k)).filter (fun n : ℕ =>
    (∀ i < k, (n/b^i)%b ≤ 1) ∧
      ((Finset.range k).filter (fun i => (n/b^i)%b=1)).card=j)
  let E := S.filter (fun n : ℕ =>
    Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))
  let T := GoldbachSparseRecovery.digitalSlice b k j
  let U := upperThird b k j
  let D (n : ℕ) : Prop :=
    (∀ i < k, Nat.mod (n / b^i) b ≤ 1) ∧
      ((range k).filter (fun i => Nat.mod (n / b^i) b = 1)).card = j
  let F := (range (b^k)).filter D
  have hTF : T = F := by
    ext n
    simp only [T,F,D,GoldbachSparseRecovery.digitalSlice,
      GoldbachSparseRecovery.digitAt,Finset.mem_filter]
    exact Finset.mem_filter
  have hSU : S = U := by
    change S = T.filter (fun n => b^k/3 ≤ n)
    rw [hTF]
    ext n
    simp only [S,F,D,Finset.mem_filter,Finset.mem_Ico,Finset.mem_range]
    tauto
  have hExp : 0 ≤ 1-δ := by linarith only [hδ₁]
  have hOne : (1:ℝ) ≤ (1 + (S.card:ℝ)) ^ (1-δ) :=
    Real.one_le_rpow (by linarith only [show (0:ℝ) ≤ S.card by positivity]) hExp
  have hConst : (0:ℝ) ≤ max 1 (4*C) := zero_le_one.trans (le_max_left _ _)
  change (E.card:ℝ) ≤ max 1 (4*C)*(1+(S.card:ℝ))^(1-δ)
  by_cases hk : k = 0
  · have hSub : E ⊆ range 1 := by
      intro n hn
      have hnB := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hn).1).1).2
      exact mem_range.mpr (by simpa only [hk,pow_zero] using hnB)
    have hCard : E.card ≤ 1 := by simpa only [card_range] using card_le_card hSub
    calc
      (E.card:ℝ) ≤ (1:ℝ) := by exact_mod_cast hCard
      _ = 1*1 := by ring
      _ ≤ _ := mul_le_mul (le_max_left _ _) hOne zero_le_one hConst
  · have hk₀ : 0 < k := Nat.pos_of_ne_zero hk
    by_cases hb₃ : b ≤ 3
    · have hSub : E ⊆ T.filter RecoveredSparseGlobal.bad := by
        intro n hn
        obtain ⟨hnS,heven,hbad⟩ := mem_filter.mp hn
        have hnU : n ∈ U := hSU ▸ hnS
        apply mem_filter.mpr
        refine ⟨(mem_filter.mp hnU).1,heven,?_⟩
        rintro ⟨p,q,hp,hq,hpq⟩
        exact hbad ⟨p,mem_range.mpr (by omega),hp,by simpa only [show n-p=q by omega] using hq⟩
      have hSize : T.card ≤ 4*S.card := by
        rw [hSU]
        exact full_card_le_four_upper hb hb₃ hk₀ hlow
      have hSizeR : (T.card:ℝ) ≤ 4*(S.card:ℝ) := by exact_mod_cast hSize
      have hBase : 1+(T.card:ℝ) ≤ 4*(1+(S.card:ℝ)) := by linarith only [hSizeR]
      have hpow : (1+(T.card:ℝ))^(1-δ) ≤ 4*(1+(S.card:ℝ))^(1-δ) := by
        calc
          _ ≤ (4*(1+(S.card:ℝ)))^(1-δ) :=
            Real.rpow_le_rpow (by positivity) hBase hExp
          _ = (4:ℝ)^(1-δ)*(1+(S.card:ℝ))^(1-δ) :=
            Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_self_of_one_le (by norm_num) (by linarith only [hδ₀]))
            (Real.rpow_nonneg (by positivity) _)
      calc
        _ ≤ ((T.filter RecoveredSparseGlobal.bad).card:ℝ) := by exact_mod_cast card_le_card hSub
        _ ≤ C*(1+(T.card:ℝ))^(1-δ) := hFull k j hlow hhigh
        _ ≤ C*(4*(1+(S.card:ℝ))^(1-δ)) := mul_le_mul_of_nonneg_left hpow hC.le
        _ = (4*C)*(1+(S.card:ℝ))^(1-δ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (by positivity) _)
    · have hEmpty : S = ∅ := hSU.trans (upper_empty (by omega) hk₀ hhigh)
      have hE : E = ∅ := by simp [E,hEmpty]
      rw [hE,card_empty,Nat.cast_zero]
      exact mul_nonneg hConst (Real.rpow_nonneg (by positivity) _)
