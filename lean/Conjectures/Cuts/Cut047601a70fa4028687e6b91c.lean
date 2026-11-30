import Mathlib

-- child 1 zh: 保留每个奇素因子 p 整除 N 时的因子 (p−1)/(p−2)，给出中央五次根粗筛候选数的统一正下界。
-- child 1 en: Lower-bound the central fifth-rough count on the scale N times the full local singular product divided by log squared.
-- child 2 zh: 对每个固定指数带 Nᵃ<q≤Nᵇ（1/3<a<b），给出原始有序半素数对数目的上界，在完整奇异乘积尺度上系数为 (16384/3)log(b/a) 加任意正误差。
-- child 2 en: Bound actual ordered balanced-pair counts on each fixed exponent band by (16384/3) log(b/a) plus an arbitrary tolerance on the full singular-product scale.
-- child 3 zh: 对完全位于 (1/3,1/2) 内的每个闭指数区间，按反射素数 p 计数严格有序互素因子分解，在原候选数的五分之二以下保留统一正余量。
-- child 3 en: Count reflected prime targets on compact exponent intervals strictly inside (1/3,1/2) and save a fixed positive fraction, independent of both endpoints, below two fifths of the candidate count.

theorem Conjectures.Cuts.Cut047601a70fa4028687e6b91c
    (mass : let C := fun N : ℕ => (Finset.range N).filter (fun p =>
      p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    let G := fun N : ℕ => ∏ p ∈ N.primeFactors.filter (fun p => 2<p), (1+1/((p:ℝ)-2))
    ∃ c : ℝ, 0<c ∧ ∃ T : ℕ, ∀ N ≥ T, Even N →
      c*(N:ℝ)*G N ≤ ((C N).card:ℝ)*(Real.log N)^2)
    (bands : let H := fun N : ℕ => ((Finset.range N).product (Finset.range N)).filter (fun t =>
      t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧ N < t.1^3 ∧
      N < 3*(t.1*t.2) ∧ 3*(t.1*t.2) < 2*N ∧ (N-t.1*t.2).Prime)
    let G := fun N : ℕ => ∏ p ∈ N.primeFactors.filter (fun p => 2<p), (1+1/((p:ℝ)-2))
    ∀ a b e : ℝ, 1/3<a → a<b → 0<e → ∃ T : ℕ, ∀ N ≥ T, Even N →
      (((H N).filter (fun t : ℕ × ℕ => (N:ℝ)^a < (t.1:ℝ) ∧ (t.1:ℝ) ≤ (N:ℝ)^b)).card:ℝ)
        * (Real.log N)^2 ≤ ((16384/3)*Real.log (b/a)+e)*(N:ℝ)*G N)
    (compact : let C := fun N : ℕ => (Finset.range N).filter (fun p =>
      p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    let target := fun (N : ℕ) (b t : ℝ) => (Finset.Ico 2 N).filter
      (fun p => p.Prime ∧ N<3*p ∧ 3*p<2*N ∧
        0 < (((Finset.range N).product (Finset.range N)).filter
          (fun v : ℕ × ℕ => v.1.Prime ∧ v.2.Prime ∧ v.1<v.2 ∧
            (N:ℝ)^b ≤ (v.1:ℝ) ∧ (v.1:ℝ) ≤ (N:ℝ)^t ∧ (v.1*v.2).Coprime N ∧ N-p=v.1*v.2)).card)
    ∃ δ : ℝ, 0<δ ∧ ∀ b t : ℝ, 1/3<b → b<t → t<1/2 → ∃ T : ℕ, ∀ N ≥ T, Even N →
      ((target N b t).card:ℝ) ≤ (2/5-δ)*((C N).card:ℝ)) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧ x1 < (x1 - x2).minFac ^ (5 : ℕ)}; have x2 : ℕ → Finset (ℕ × ℕ) := fun (x2 : ℕ) => {x3 ∈ (Finset.range x2).product (Finset.range x2) | Nat.Prime x3.1 ∧ Nat.Prime x3.2 ∧ x3.1 ≤ x3.2 ∧ x2 < x3.1 ^ (3 : ℕ) ∧ x2 < (3 : ℕ) * (x3.1 * x3.2) ∧ (3 : ℕ) * (x3.1 * x3.2) < (2 : ℕ) * x2 ∧ Nat.Prime (x2 - x3.1 * x3.2)}; let x3 : ℕ → ℝ → ℕ × ℕ → Prop := fun (x3 : ℕ) (x4 : ℝ) (x5 : ℕ × ℕ) => x5.1 < x5.2 ∧ (x5.1 * x5.2).Coprime x3 ∧ (↑x3 : ℝ) ^ x4 ≤ (↑x5.1 : ℝ); ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∀ (x5 : ℝ), (1 / 3 : ℝ) < x5 → x5 < (1 / 2 : ℝ) → ∃ (x8 : ℕ), ∀ x9 ≥ x8, Even x9 → (↑(Finset.filter (x3 x9 x5) (x2 x9)).card : ℝ) ≤ ((2 / 5 : ℝ) - x4) * (↑(x1 x9).card : ℝ)) := by
  classical
  intro C H interior
  let G := fun N : ℕ => ∏ p ∈ N.primeFactors.filter (fun p => 2<p), (1+1/((p:ℝ)-2))
  let target := fun (N : ℕ) (b t : ℝ) => (Finset.Ico 2 N).filter
      (fun p => p.Prime ∧ N<3*p ∧ 3*p<2*N ∧
        0 < (((Finset.range N).product (Finset.range N)).filter
          (fun v : ℕ × ℕ => v.1.Prime ∧ v.2.Prime ∧ v.1<v.2 ∧
            (N:ℝ)^b ≤ (v.1:ℝ) ∧ (v.1:ℝ) ≤ (N:ℝ)^t ∧ (v.1*v.2).Coprime N ∧ N-p=v.1*v.2)).card)
  obtain ⟨c,hc,Tc,hm⟩ := mass
  obtain ⟨δ,hδ,hcompact⟩ := compact
  let u := min (δ*c/(4*16384)) (Real.log (3/2:ℝ)/2)
  have hl : 0<Real.log (3/2:ℝ) := Real.log_pos (by norm_num)
  have hu : 0<u := lt_min (by positivity) (by positivity)
  have huHi : u < Real.log (3/2:ℝ) := (min_le_right _ _).trans_lt (by linarith)
  have huMax : u≤δ*c/(4*16384) := min_le_left _ _
  let a := (1/2:ℝ)/Real.exp u
  have ep := Real.exp_pos u
  have eh := Real.exp_lt_exp.mpr huHi
  rw [Real.exp_log (by norm_num : (0:ℝ)<3/2)] at eh
  have el := Real.one_lt_exp_iff.mpr hu
  have af : 1/3<a := (lt_div_iff₀ ep).mpr (by linarith)
  have ah : a<1/2 := (div_lt_iff₀ ep).mpr (by linarith)
  have logA : Real.log ((1/2:ℝ)/a) = u := by
    rw [show (1/2:ℝ)/a = Real.exp u by dsimp [a]; field_simp, Real.log_exp]
  obtain ⟨Ta,hband⟩ := bands a (1/2) (δ*c/4) af ah (by positivity)
  refine ⟨δ/2,by positivity,?_⟩
  intro b hb bh
  let s := (max b a + 1/2)/2
  have mx : max b a < 1/2 := max_lt bh ah
  have ms : max b a < s := by dsimp [s]; linarith
  have bs := (le_max_left b a).trans_lt ms
  have as' := (le_max_right b a).trans_lt ms
  have sh : s<1/2 := by dsimp [s]; linarith
  obtain ⟨Ts,hcore⟩ := hcompact b s hb bs sh
  refine ⟨max 2 (max Tc (max Ta Ts)),?_⟩
  intro N hN he
  have h2 := (le_max_left 2 (max Tc (max Ta Ts))).trans hN
  have hT := (le_max_right 2 (max Tc (max Ta Ts))).trans hN
  have hT' := (le_max_right Tc (max Ta Ts)).trans hT
  have n1 : (1:ℝ)<N := by exact_mod_cast (by omega : 1<N)
  let P := (H N).filter (interior N b)
  let cutBelow := P.filter (fun t : ℕ × ℕ => (t.1:ℝ) ≤ (N:ℝ)^s)
  let tail := (H N).filter (fun t : ℕ × ℕ => (N:ℝ)^a < (t.1:ℝ) ∧ (t.1:ℝ) ≤ (N:ℝ)^(1/2:ℝ))
  let L := (Real.log (N:ℝ))^2
  have lp : 0<L := sq_pos_of_pos (Real.log_pos n1)
  have gpos : 0≤G N := by
    apply Finset.prod_nonneg
    intro p hp
    have pr : (2:ℝ)<p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have non : 0≤1/((p:ℝ)-2) := one_div_nonneg.mpr (by linarith)
    linarith
  have M := hm N ((le_max_left _ _).trans hT) he
  change c*(N:ℝ)*G N ≤ ((C N).card:ℝ)*L at M
  have bound := hband N ((le_max_left _ _).trans hT') he
  change (tail.card:ℝ)*L ≤ ((16384/3)*Real.log ((1/2:ℝ)/a)+δ*c/4)*(N:ℝ)*G N at bound
  rw [logA] at bound
  have cf : (16384/3:ℝ)*u+δ*c/4 ≤ δ/2*c := by nlinarith only [huMax,mul_pos hδ hc]
  have tailCount : (tail.card:ℝ) ≤ δ/2*((C N).card:ℝ) := by
    apply le_of_mul_le_mul_right _ lp
    calc
      _ ≤ _ := bound
      _ ≤ δ/2*c*(N:ℝ)*G N := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right cf (Nat.cast_nonneg _)) gpos
      _ = δ/2*(c*(N:ℝ)*G N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left M (by positivity : 0≤δ/2)
      _ = _ := (mul_assoc _ _ _).symm
  have cover : P ⊆ cutBelow ∪ tail := by
    rintro ⟨q,r⟩ hp
    by_cases hcq : (q:ℝ) ≤ (N:ℝ)^s
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,hcq⟩)
    · obtain ⟨hH,hqr,_,_⟩ := Finset.mem_filter.mp hp
      have high := (Finset.mem_filter.mp hH).2.2.2.2.2.2.1
      change q<r at hqr
      change 3*(q*r)<2*N at high
      have qq := Nat.mul_le_mul_left q hqr.le
      have square : q^2 ≤ N := by rw [pow_two]; omega
      have top : (q:ℝ) ≤ (N:ℝ)^(1/2:ℝ) := by
        rw [one_div]
        apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg q) (Nat.cast_nonneg N)
          (by norm_num : (0:ℝ)<2)).mpr
        rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
        exact_mod_cast square
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hH,
        (Real.rpow_le_rpow_of_exponent_le n1.le as'.le).trans_lt (lt_of_not_ge hcq),top⟩)
  have belowCount : cutBelow.card ≤ (target N b s).card := by
    apply Finset.card_le_card_of_injOn (fun t : ℕ × ℕ => N-t.1*t.2)
    · rintro ⟨q,r⟩ ht
      obtain ⟨hP,qs⟩ := Finset.mem_filter.mp ht
      obtain ⟨hH,hqr,hcop,qb⟩ := Finset.mem_filter.mp hP
      obtain ⟨hin,hq,hr,_,_,lo,hi,pp⟩ := Finset.mem_filter.mp hH
      change N<3*(q*r) at lo
      change 3*(q*r)<2*N at hi
      change (N-q*r).Prime at pp
      have le : q*r≤N := by omega
      have hpN : N-q*r<N := by omega
      have hlp : N<3*(N-q*r) := by omega
      have hhp : 3*(N-q*r)<2*N := by omega
      change (N-q*r) ∈ target N b s
      simp only [target,Finset.mem_filter,Finset.mem_Ico]
      refine ⟨⟨pp.two_le,hpN⟩,pp,hlp,hhp,Finset.card_pos.mpr ?_⟩
      exact ⟨(q,r),Finset.mem_filter.mpr ⟨hin,hq,hr,hqr,qb,qs,hcop,Nat.sub_sub_self le⟩⟩
    · rintro ⟨q,r⟩ h1 ⟨q',r'⟩ h2 eq
      obtain ⟨hP1,_⟩ := Finset.mem_filter.mp h1
      obtain ⟨hP2,_⟩ := Finset.mem_filter.mp h2
      obtain ⟨hH1,hqr,_,_⟩ := Finset.mem_filter.mp hP1
      obtain ⟨hH2,hqr',_,_⟩ := Finset.mem_filter.mp hP2
      obtain ⟨_,hq,_,_,_,_,hi,_⟩ := Finset.mem_filter.mp hH1
      obtain ⟨_,hq',hr',_,_,_,hi',_⟩ := Finset.mem_filter.mp hH2
      change N-q*r=N-q'*r' at eq
      change 3*(q*r)<2*N at hi
      change 3*(q'*r')<2*N at hi'
      change q<r at hqr
      change q'<r' at hqr'
      have same : q*r=q'*r' := by omega
      have hd : q ∣ q'*r' := same ▸ dvd_mul_right q r
      rcases hq.dvd_mul.mp hd with h | h
      · have e : q=q' := (Nat.prime_dvd_prime_iff_eq hq hq').mp h
        subst q'
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hq.pos same)
      · have e : q=r' := (Nat.prime_dvd_prime_iff_eq hq hr').mp h
        have e' : r=q' := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa only [← e, Nat.mul_comm q' q] using same)
        omega
  have total : (P.card:ℝ) ≤ (cutBelow.card:ℝ) + (tail.card:ℝ) := by
    have h := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    exact (Nat.cast_le.mpr h).trans_eq (Nat.cast_add _ _)
  have small : (cutBelow.card:ℝ) ≤ (2/5-δ)*((C N).card:ℝ) :=
    (Nat.cast_le.mpr belowCount).trans (hcore N ((le_max_right _ _).trans hT') he)
  change (P.card:ℝ) ≤ (2/5-δ/2)*((C N).card:ℝ)
  nlinarith only [total,small,tailCount]
