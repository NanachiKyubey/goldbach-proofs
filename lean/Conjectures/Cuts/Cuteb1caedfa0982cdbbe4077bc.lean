import Mathlib

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical
noncomputable section

-- child 1 zh: 在每个充分大的平方根窗口中，真实哥德巴赫例外若落在傅里叶预测值高于 3Y/16 的位置，其总数至多为 x^(799/1600)。预测值为偶移平均加中分母弧的带符号修正。
-- child 1 en: In every large square-root window, at most x^(799/1600) actual misses have predictor above 3Y/16. The predictor is the even-shift mean plus the signed middle-arc correction.
-- child 2 zh: 在每个平方根窗口，偶数位置中预测值不超过 3Y/16 的个数至多为 C x^b，某固定 0≤b<1/2 对所有窗口成立。此命题仅涉及冻结的素数多项式和频率掩码。
-- child 2 en: In every large square-root window, at most C x^b even positions have predictor at most 3Y/16, with a fixed 0≤b<1/2. This signed lower-tail estimate uses only the specified prime polynomials and frequency mask.
theorem Conjectures.Cuts.Cuteb1caedfa0982cdbbe4077bc
    (hlocal : (∃ T : ℕ, ∀ x : ℕ, T ≤ x →
  ((((Icc x (x+x.sqrt)).filter (fun n => (fun n : ℕ => 4 ≤ n ∧ Even n ∧
  ∀ p ∈ Finset.range (n+1), ¬(Nat.Prime p ∧ Nat.Prime (n-p))) n ∧ ¬(fun x n : ℕ =>
    let Y := ⌈((2*x:ℕ):ℝ)^(7/10:ℝ)⌉₊
    let L := ⌈((2*Y:ℕ):ℝ)^(7/10:ℝ)⌉₊
    let M := 3*Y
    let D := ⌈(M:ℝ)^(23/80:ℝ)⌉₊
    let wave := fun (k : ℤ) (u : ℝ) => Complex.exp (Complex.I*((2*Real.pi*(k:ℝ)*u:ℝ):ℂ))
    let pol := fun (S : Finset ℕ) (u : ℝ) => ∑ p ∈ S,
      ((if p.Prime then Real.log (p:ℝ) else 0:ℝ):ℂ)*wave p u
    let box := fun u : ℝ => (L:ℂ)⁻¹ * ∑ r ∈ range L, wave (-(2*((r+1:ℕ):ℤ))) u
    let F := fun u : ℝ => pol (Icc 0 M) u * pol (Icc (x-2*Y) x) u * wave (-(n:ℤ)) u
    let A : Set ℝ := (⋃ k : ℤ, {u : ℝ | |u-(k:ℝ)/2| ≤ (x:ℝ)^(-199/400:ℝ)})ᶜ ∩
      {u : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤D ∧ a≤q ∧ a.Coprime q ∧ |u-(a:ℝ)/q| ≤ (D:ℝ)/((q:ℝ)*M)}
    (∫ u in (0:ℝ)..1, box u * F u).re +
      (∫ u in (0:ℝ)..1, A.indicator (fun t => (1-box t)*F t) u).re ≤ 3*(Y:ℝ)/16) x n)).card:ℝ)
    ≤ (x:ℝ)^(799/1600:ℝ))))
    (htail : ∃ b C : ℝ, 0≤b ∧ b<1/2 ∧ 0<C ∧ ∃ T : ℕ, ∀ x : ℕ, T≤x →
      (((Icc x (x+x.sqrt)).filter (fun n => Even n ∧ (fun x n : ℕ =>
    let Y := ⌈((2*x:ℕ):ℝ)^(7/10:ℝ)⌉₊
    let L := ⌈((2*Y:ℕ):ℝ)^(7/10:ℝ)⌉₊
    let M := 3*Y
    let D := ⌈(M:ℝ)^(23/80:ℝ)⌉₊
    let wave := fun (k : ℤ) (u : ℝ) => Complex.exp (Complex.I*((2*Real.pi*(k:ℝ)*u:ℝ):ℂ))
    let pol := fun (S : Finset ℕ) (u : ℝ) => ∑ p ∈ S,
      ((if p.Prime then Real.log (p:ℝ) else 0:ℝ):ℂ)*wave p u
    let box := fun u : ℝ => (L:ℂ)⁻¹ * ∑ r ∈ range L, wave (-(2*((r+1:ℕ):ℤ))) u
    let F := fun u : ℝ => pol (Icc 0 M) u * pol (Icc (x-2*Y) x) u * wave (-(n:ℤ)) u
    let A : Set ℝ := (⋃ k : ℤ, {u : ℝ | |u-(k:ℝ)/2| ≤ (x:ℝ)^(-199/400:ℝ)})ᶜ ∩
      {u : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤D ∧ a≤q ∧ a.Coprime q ∧ |u-(a:ℝ)/q| ≤ (D:ℝ)/((q:ℝ)*M)}
    (∫ u in (0:ℝ)..1, box u * F u).re +
      (∫ u in (0:ℝ)..1, A.indicator (fun t => (1-box t)*F t) u).re ≤ 3*(Y:ℝ)/16) x n)).card:ℝ) ≤ C*(x:ℝ)^b) :
    (∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → x5 ≤ x4 → (↑x4 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x5 : ℝ) → (↑x5 : ℝ) ^ (6 / 5 : ℝ) < (↑x4 : ℝ) → (↑{x10 ∈ Finset.Icc (x4 - x5) x4 | (4 : ℕ) ≤ x10 ∧ Even x10 ∧ ∀ x11 ∈ Finset.range (x10 + (1 : ℕ)), ¬(Nat.Prime x11 ∧ Nat.Prime (x10 - x11))}.card : ℝ) ≤ x2 * (↑x5 : ℝ) ^ ((1 : ℝ) - x1)) := by
  have cover_backward (bad : ℕ → Prop) [DecidablePred bad]
      {X H m : ℕ} (hHX : H ≤ X) (hm : 0 < m) (hmH : m ≤ H)
      {D : ℝ} (hD : 0 ≤ D)
      (hlocal : ∀ y : ℕ, X-H ≤ y → y ≤ X →
        (((Icc y (y+m)).filter bad).card : ℝ) ≤ (m : ℝ) * D) :
      (((Icc (X-H) X).filter bad).card : ℝ) ≤ 2 * (H : ℝ) * D := by
    let a := X-H
    let blocks := range (H/m+1)
    let part (i : ℕ) := (Icc (a+i*m) (a+i*m+m)).filter bad
    have ha : a + H = X := Nat.sub_add_cancel hHX
    have hsub : (Icc a X).filter bad ⊆ blocks.biUnion part := by
      intro n hn
      obtain ⟨hnI,hbad⟩ := mem_filter.mp hn
      obtain ⟨han,hnX⟩ := mem_Icc.mp hnI
      let i := (n-a)/m
      have hdiff : n-a ≤ H := by omega
      have hi : i ≤ H/m := Nat.div_le_div_right hdiff
      have hlo : i*m ≤ n-a := Nat.div_mul_le_self _ _
      have hup := Nat.lt_mul_div_succ (n-a) hm
      change n-a < m*(i+1) at hup
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m i] at hup
      exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega),
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hbad⟩⟩
    have hcnt := (card_le_card hsub).trans card_biUnion_le
    have hbound (i : ℕ) (hi : i ∈ blocks) :
        ((part i).card : ℝ) ≤ (m:ℝ)*D := by
      have hi' : i ≤ H/m := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have his := (Nat.mul_le_mul_right m hi').trans (Nat.div_mul_le_self H m)
      exact hlocal (a+i*m) (by dsimp [a]; omega) (by omega)
    have htiles : (H/m+1)*m ≤ 2*H := by
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.div_mul_le_self H m
      omega
    calc
      _ ≤ ∑ i ∈ blocks, ((part i).card : ℝ) := by exact_mod_cast hcnt
      _ ≤ ∑ _i ∈ blocks, (m:ℝ)*D := sum_le_sum hbound
      _ = (↑((H/m+1)*m) : ℝ)*D := by simp [blocks, mul_assoc]
      _ ≤ 2*(H:ℝ)*D := mul_le_mul_of_nonneg_right (by exact_mod_cast htiles) hD
  have tile_sector {bad : ℕ → Prop} [DecidablePred bad] {b C : ℝ}
      (hb : 0≤b) (hb' : b<1/2) (hC : 0<C) {T : ℕ}
      (hlocal : ∀ y : ℕ, T≤y → (((Icc y (y+y.sqrt)).filter bad).card:ℝ) ≤ C*(y:ℝ)^b) :
      ∃ d A : ℝ, 0<d ∧ d<1 ∧ 0<A ∧ ∃ R : ℕ, ∀ X H : ℕ,
        R≤X → H≤X → (X:ℝ)^(1/2:ℝ) ≤ H → (H:ℝ)^(6/5:ℝ) < X →
        (((Icc (X-H) X).filter bad).card:ℝ) ≤ A*(H:ℝ)^(1-d) := by
    let d : ℝ := 1/2-b
    have hd : 0<d := by dsimp [d]; linarith
    refine ⟨d,8*C,hd,by dsimp [d]; linarith,by positivity,max (2*T) 4096,?_⟩
    intro X H hX hHX hroot hsector
    have hlarge := (le_max_right _ _).trans hX
    have hXT := (le_max_left _ _).trans hX
    have hXp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
    have hrX : Real.sqrt (X:ℝ) ≤ H := by simpa [Real.sqrt_eq_rpow] using hroot
    have hH32 : (32:ℝ) ≤ H := (Real.le_sqrt (by norm_num) hXp.le |>.mpr
      (by exact_mod_cast (show 32^2 ≤ X by omega))).trans hrX
    have hHp : (0:ℝ)<H := by linarith
    have hhalf : 2*H≤X := by
      have htwo : (2:ℝ)≤(H:ℝ)^(1/5:ℝ) := by
        calc
          (2:ℝ) = ((2:ℝ)^(5:ℝ))^(1/5:ℝ) := by rw [←Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ _ := Real.rpow_le_rpow (by positivity) (by norm_num; exact_mod_cast hH32) (by norm_num)
      rw [show (6/5:ℝ)=1+1/5 by norm_num,Real.rpow_add hHp, Real.rpow_one] at hsector
      exact_mod_cast (show 2*(H:ℝ)≤X by nlinarith only [hsector,mul_le_mul_of_nonneg_left htwo hHp.le])
    let m := (X/2).sqrt
    have hm : 0 < m := Nat.sqrt_pos.mpr (by omega)
    have hmH : m≤H := by
      have hh : (m:ℝ)≤Real.sqrt (X:ℝ) := Real.nat_sqrt_le_real_sqrt.trans
        (Real.sqrt_le_sqrt (by exact_mod_cast (Nat.div_le_self X 2)))
      exact_mod_cast hh.trans hrX
    have hcmp : Real.sqrt (X:ℝ) ≤ 4*m := by
      have hz := Nat.lt_succ_sqrt' (X/2)
      change X/2 < (m+1)^2 at hz
      have hxm : X ≤ 16*m^2 := by
        have ha : X ≤ 2*(X/2)+1 := by omega
        nlinarith [Nat.mul_le_mul_left m (show 1 ≤ m by omega)]
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity,?_⟩
      have hh : (X:ℝ)≤16*(m:ℝ)^2 := by exact_mod_cast hxm
      nlinarith only [hh]
    let D := 4*C/(X:ℝ)^d
    have hD : 0≤D := by dsimp [D]; positivity
    have hloc (y : ℕ) (hy : X-H≤y) (hy' : y≤X) :
        (((Icc y (y+m)).filter bad).card:ℝ) ≤ (m:ℝ)*D := by
      have hmle : m≤y.sqrt := Nat.sqrt_le_sqrt (by omega)
      have hsub : (Icc y (y+m)).filter bad ⊆ (Icc y (y+y.sqrt)).filter bad :=
        filter_subset_filter _ (Icc_subset_Icc_right (by omega))
      have hh := (Nat.cast_le.mpr (card_le_card hsub) : (_:ℝ)≤_).trans (hlocal y (by omega))
      apply hh.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hy' : (y:ℝ)≤X) hb) hC.le).trans ?_)
      change C*(X:ℝ)^b ≤ (m:ℝ)*(4*C/(X:ℝ)^d)
      rw [←mul_div_assoc,le_div_iff₀ (Real.rpow_pos_of_pos hXp _),mul_assoc,←Real.rpow_add hXp,
        show b+d=1/2 by dsimp [d]; ring,←Real.sqrt_eq_rpow]
      nlinarith only [mul_le_mul_of_nonneg_left hcmp hC.le]
    have hv := cover_backward bad hHX hm hmH hD hloc
    apply hv.trans
    change 2*(H:ℝ)*(4*C/(X:ℝ)^d) ≤ _
    rw [←mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos hXp _)]
    have hp := Real.rpow_le_rpow hHp.le (by exact_mod_cast hHX : (H:ℝ)≤X) hd.le
    calc
      _ = 8*C*(H:ℝ)^(1-d)*(H:ℝ)^d := by
        rw [mul_assoc (8*C),←Real.rpow_add hHp,sub_add_cancel,Real.rpow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  obtain ⟨T,hT⟩ := hlocal
  obtain ⟨b,C,hb,hb',hC,R,hR⟩ := htail
  let e := max b (799/1600:ℝ)
  apply tile_sector (bad:=(fun n : ℕ => 4 ≤ n ∧ Even n ∧
  ∀ p ∈ Finset.range (n+1), ¬(Nat.Prime p ∧ Nat.Prime (n-p)))) (b:=e) (C:=1+C) (T:=max (max T R) 1)
    (hb.trans (le_max_left ..)) (max_lt hb' (by norm_num)) (by linarith)
  intro x hx
  have hTR := (le_max_left ..).trans hx
  have ht := hT x ((le_max_left ..).trans hTR)
  have hr := hR x ((le_max_right ..).trans hTR)
  let I := Icc x (x+x.sqrt)
  have hsub : I.filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧
  ∀ p ∈ Finset.range (n+1), ¬(Nat.Prime p ∧ Nat.Prime (n-p))) ⊆ I.filter (fun n => (fun n : ℕ => 4 ≤ n ∧ Even n ∧
  ∀ p ∈ Finset.range (n+1), ¬(Nat.Prime p ∧ Nat.Prime (n-p))) n ∧ ¬(fun x n : ℕ =>
    let Y := ⌈((2*x:ℕ):ℝ)^(7/10:ℝ)⌉₊
    let L := ⌈((2*Y:ℕ):ℝ)^(7/10:ℝ)⌉₊
    let M := 3*Y
    let D := ⌈(M:ℝ)^(23/80:ℝ)⌉₊
    let wave := fun (k : ℤ) (u : ℝ) => Complex.exp (Complex.I*((2*Real.pi*(k:ℝ)*u:ℝ):ℂ))
    let pol := fun (S : Finset ℕ) (u : ℝ) => ∑ p ∈ S,
      ((if p.Prime then Real.log (p:ℝ) else 0:ℝ):ℂ)*wave p u
    let box := fun u : ℝ => (L:ℂ)⁻¹ * ∑ r ∈ range L, wave (-(2*((r+1:ℕ):ℤ))) u
    let F := fun u : ℝ => pol (Icc 0 M) u * pol (Icc (x-2*Y) x) u * wave (-(n:ℤ)) u
    let A : Set ℝ := (⋃ k : ℤ, {u : ℝ | |u-(k:ℝ)/2| ≤ (x:ℝ)^(-199/400:ℝ)})ᶜ ∩
      {u : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤D ∧ a≤q ∧ a.Coprime q ∧ |u-(a:ℝ)/q| ≤ (D:ℝ)/((q:ℝ)*M)}
    (∫ u in (0:ℝ)..1, box u * F u).re +
      (∫ u in (0:ℝ)..1, A.indicator (fun t => (1-box t)*F t) u).re ≤ 3*(Y:ℝ)/16) x n) ∪
      I.filter (fun n => Even n ∧ (fun x n : ℕ =>
    let Y := ⌈((2*x:ℕ):ℝ)^(7/10:ℝ)⌉₊
    let L := ⌈((2*Y:ℕ):ℝ)^(7/10:ℝ)⌉₊
    let M := 3*Y
    let D := ⌈(M:ℝ)^(23/80:ℝ)⌉₊
    let wave := fun (k : ℤ) (u : ℝ) => Complex.exp (Complex.I*((2*Real.pi*(k:ℝ)*u:ℝ):ℂ))
    let pol := fun (S : Finset ℕ) (u : ℝ) => ∑ p ∈ S,
      ((if p.Prime then Real.log (p:ℝ) else 0:ℝ):ℂ)*wave p u
    let box := fun u : ℝ => (L:ℂ)⁻¹ * ∑ r ∈ range L, wave (-(2*((r+1:ℕ):ℤ))) u
    let F := fun u : ℝ => pol (Icc 0 M) u * pol (Icc (x-2*Y) x) u * wave (-(n:ℤ)) u
    let A : Set ℝ := (⋃ k : ℤ, {u : ℝ | |u-(k:ℝ)/2| ≤ (x:ℝ)^(-199/400:ℝ)})ᶜ ∩
      {u : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤D ∧ a≤q ∧ a.Coprime q ∧ |u-(a:ℝ)/q| ≤ (D:ℝ)/((q:ℝ)*M)}
    (∫ u in (0:ℝ)..1, box u * F u).re +
      (∫ u in (0:ℝ)..1, A.indicator (fun t => (1-box t)*F t) u).re ≤ 3*(Y:ℝ)/16) x n) := by
    intro n hn
    obtain ⟨hin,hmiss⟩ := mem_filter.mp hn
    by_cases hh : (fun x n : ℕ =>
    let Y := ⌈((2*x:ℕ):ℝ)^(7/10:ℝ)⌉₊
    let L := ⌈((2*Y:ℕ):ℝ)^(7/10:ℝ)⌉₊
    let M := 3*Y
    let D := ⌈(M:ℝ)^(23/80:ℝ)⌉₊
    let wave := fun (k : ℤ) (u : ℝ) => Complex.exp (Complex.I*((2*Real.pi*(k:ℝ)*u:ℝ):ℂ))
    let pol := fun (S : Finset ℕ) (u : ℝ) => ∑ p ∈ S,
      ((if p.Prime then Real.log (p:ℝ) else 0:ℝ):ℂ)*wave p u
    let box := fun u : ℝ => (L:ℂ)⁻¹ * ∑ r ∈ range L, wave (-(2*((r+1:ℕ):ℤ))) u
    let F := fun u : ℝ => pol (Icc 0 M) u * pol (Icc (x-2*Y) x) u * wave (-(n:ℤ)) u
    let A : Set ℝ := (⋃ k : ℤ, {u : ℝ | |u-(k:ℝ)/2| ≤ (x:ℝ)^(-199/400:ℝ)})ᶜ ∩
      {u : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤D ∧ a≤q ∧ a.Coprime q ∧ |u-(a:ℝ)/q| ≤ (D:ℝ)/((q:ℝ)*M)}
    (∫ u in (0:ℝ)..1, box u * F u).re +
      (∫ u in (0:ℝ)..1, A.indicator (fun t => (1-box t)*F t) u).re ≤ 3*(Y:ℝ)/16) x n
    · exact mem_union_right _ (mem_filter.mpr ⟨hin,hmiss.2.1,hh⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hin,hmiss,hh⟩)
  have hcount := (card_le_card hsub).trans (card_union_le ..)
  have hx1 : (1:ℝ)≤x := by exact_mod_cast (le_max_right _ _).trans hx
  have h1 := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_right b (799/1600:ℝ))
  have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1
    (le_max_left b (799/1600:ℝ))) hC.le
  have hreal : ((I.filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧
  ∀ p ∈ Finset.range (n+1), ¬(Nat.Prime p ∧ Nat.Prime (n-p)))).card:ℝ) ≤
      ((I.filter (fun n => (fun n : ℕ => 4 ≤ n ∧ Even n ∧
  ∀ p ∈ Finset.range (n+1), ¬(Nat.Prime p ∧ Nat.Prime (n-p))) n ∧ ¬(fun x n : ℕ =>
    let Y := ⌈((2*x:ℕ):ℝ)^(7/10:ℝ)⌉₊
    let L := ⌈((2*Y:ℕ):ℝ)^(7/10:ℝ)⌉₊
    let M := 3*Y
    let D := ⌈(M:ℝ)^(23/80:ℝ)⌉₊
    let wave := fun (k : ℤ) (u : ℝ) => Complex.exp (Complex.I*((2*Real.pi*(k:ℝ)*u:ℝ):ℂ))
    let pol := fun (S : Finset ℕ) (u : ℝ) => ∑ p ∈ S,
      ((if p.Prime then Real.log (p:ℝ) else 0:ℝ):ℂ)*wave p u
    let box := fun u : ℝ => (L:ℂ)⁻¹ * ∑ r ∈ range L, wave (-(2*((r+1:ℕ):ℤ))) u
    let F := fun u : ℝ => pol (Icc 0 M) u * pol (Icc (x-2*Y) x) u * wave (-(n:ℤ)) u
    let A : Set ℝ := (⋃ k : ℤ, {u : ℝ | |u-(k:ℝ)/2| ≤ (x:ℝ)^(-199/400:ℝ)})ᶜ ∩
      {u : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤D ∧ a≤q ∧ a.Coprime q ∧ |u-(a:ℝ)/q| ≤ (D:ℝ)/((q:ℝ)*M)}
    (∫ u in (0:ℝ)..1, box u * F u).re +
      (∫ u in (0:ℝ)..1, A.indicator (fun t => (1-box t)*F t) u).re ≤ 3*(Y:ℝ)/16) x n)).card:ℝ) +
      ((I.filter (fun n => Even n ∧ (fun x n : ℕ =>
    let Y := ⌈((2*x:ℕ):ℝ)^(7/10:ℝ)⌉₊
    let L := ⌈((2*Y:ℕ):ℝ)^(7/10:ℝ)⌉₊
    let M := 3*Y
    let D := ⌈(M:ℝ)^(23/80:ℝ)⌉₊
    let wave := fun (k : ℤ) (u : ℝ) => Complex.exp (Complex.I*((2*Real.pi*(k:ℝ)*u:ℝ):ℂ))
    let pol := fun (S : Finset ℕ) (u : ℝ) => ∑ p ∈ S,
      ((if p.Prime then Real.log (p:ℝ) else 0:ℝ):ℂ)*wave p u
    let box := fun u : ℝ => (L:ℂ)⁻¹ * ∑ r ∈ range L, wave (-(2*((r+1:ℕ):ℤ))) u
    let F := fun u : ℝ => pol (Icc 0 M) u * pol (Icc (x-2*Y) x) u * wave (-(n:ℤ)) u
    let A : Set ℝ := (⋃ k : ℤ, {u : ℝ | |u-(k:ℝ)/2| ≤ (x:ℝ)^(-199/400:ℝ)})ᶜ ∩
      {u : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤D ∧ a≤q ∧ a.Coprime q ∧ |u-(a:ℝ)/q| ≤ (D:ℝ)/((q:ℝ)*M)}
    (∫ u in (0:ℝ)..1, box u * F u).re +
      (∫ u in (0:ℝ)..1, A.indicator (fun t => (1-box t)*F t) u).re ≤ 3*(Y:ℝ)/16) x n)).card:ℝ) := by exact_mod_cast hcount
  apply (hreal.trans (add_le_add ht hr)).trans
  dsimp [e]; linarith only [h1,h2]

end
