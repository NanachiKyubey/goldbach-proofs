import Mathlib

-- child 1 zh: 在高区间证明平滑的素数幂倒数和上界。减掉端点切比雪夫误差后，归一化余项至多为 0.049。
-- child 1 en: Bound the normalized smoothed prime-power reciprocal error by 0.049 after subtracting the endpoint Chebyshev error.
-- child 2 zh: 证明高区间的单侧切比雪夫界。在 6.4 乘 10 的 11 次方处分段，所需系数分别为 0.88 和 0.66。
-- child 2 en: Bound the one-sided Chebyshev error by 0.88 times the square root up to 640 billion, and by 0.66 times the square root thereafter.
-- child 3 zh: 证明遗漏的高次素数幂修正项上界。对数和平方根归一化后，常数 0.31571845212 与已累计高次幂倒数和的差至多为 0.965。
-- child 3 en: Bound the normalized deficit between 0.31571845212 and the accumulated reciprocal contributions of prime powers of exponent at least two by 0.965.

open Real Finset Chebyshev
theorem Conjectures.Cuts.Cutb6408386e4c13fb56ef22497 (hS : let P := fun z : ℕ => (Finset.Ioc 0 z).filter Nat.Prime
    let H := fun n : ℕ =>
      (∑ p∈P n.sqrt,(1:ℝ)/(2*(p:ℝ)^2))+
      ∑ p∈P n,∑ i∈Finset.range 38,if p^(i+3)≤n then
        (1:ℝ)/(((i+3:ℕ):ℝ)*(p:ℝ)^(i+3)) else 0
    ∀ y : ℝ,90000000000≤y → y≤10^12 →
      (Real.sqrt y*Real.log y)*((∑ p∈Nat.primesLE ⌊y⌋₊,(1:ℝ)/p)+H ⌊y⌋₊-
        Real.log (Real.log y)-0.57721566492)≤
      (Chebyshev.psi y-y)/Real.sqrt y+0.049) (hE : ∀ y : ℝ,90000000000≤y → y≤10^12 →
      Chebyshev.psi y-y ≤ (if y≤640000000000 then (0.88:ℝ) else 0.66)*Real.sqrt y) (hP : let P := fun z : ℕ => (Finset.Ioc 0 z).filter Nat.Prime
    let H := fun n : ℕ =>
      (∑ p∈P n.sqrt,(1:ℝ)/(2*(p:ℝ)^2))+
      ∑ p∈P n,∑ i∈Finset.range 38,if p^(i+3)≤n then
        (1:ℝ)/(((i+3:ℕ):ℝ)*(p:ℝ)^(i+3)) else 0
    ∀ y : ℝ,90000000000≤y → y≤10^12 →
      (Real.sqrt y*Real.log y)*(0.31571845212-H ⌊y⌋₊)≤0.965) : (∀ (x1 : ℕ),   (320000 : ℕ) ≤ x1 →     x1 < (32000000 : ℕ) →       ¬x1 < (10000000 : ℕ) →         have x5 : ℕ := (2 : ℕ) ^ (64 : ℕ);         have x6 : ℕ := (x1 + (1 : ℕ)) ^ (2 : ℕ) / (1024 : ℕ);         have x7 : ℝ := ↑x1 ^ (2 : ℕ) / (1024 : ℝ);         have x8 : ℝ := (↑x1 + (1 : ℝ)) ^ (2 : ℕ) / (1024 : ℝ);         ↑(∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with Nat.Prime x9, ((x5 - (1 : ℕ)) / x9 + (1 : ℕ))) / ↑x5 ≤ Real.log (Real.log x7) + 0.2614972128 + (2 : ℝ) / ((↑x1 + (1 : ℝ)) / (32 : ℝ) * Real.log x8)) := by
  let primes (z : ℕ) := (Ioc 0 z).filter Nat.Prime
  let higher (n : ℕ) : ℝ :=
    (∑ p∈primes n.sqrt,(1:ℝ)/(2*(p:ℝ)^2))+
    ∑ p∈primes n,∑ i∈range 38,if p^(i+3)≤n then (1:ℝ)/((i+3:ℕ)*(p:ℝ)^(i+3)) else 0

  let S (y : ℝ) := ∑ p∈Nat.primesLE ⌊y⌋₊,(1:ℝ)/p
  let R (y : ℝ) := sqrt y*log y
  let J (y : ℝ) := S y+higher ⌊y⌋₊
  let D : ℕ := 2^64
  let paid (n : ℕ) := ∑ p∈Nat.primesLE n,((D-1)/p+1)
  let x (k : ℕ) : ℝ := (k:ℝ)^2/1024
  let y (k : ℕ) : ℝ := ((k:ℝ)+1)^2/1024
  have log_large {t : ℝ} (ht : 500000000≤t) : 20≤log t := by
    have hp : 0<t := by linarith
    apply (le_log_iff_exp_le hp).mpr
    calc
      exp (20:ℝ)=(exp 1)^20 := by rw [←exp_nat_mul];norm_num
      _ ≤ (2.72:ℝ)^20 := pow_le_pow_left₀ (exp_pos _).le (exp_one_lt_d9.le.trans (by norm_num)) _
      _ ≤ _ := by norm_num at ht ⊢;linarith only [ht]
  have log_small {t : ℝ} (ht : t≤10^12) (hp : 0<t) : log t≤28 := by
    apply (log_le_iff_le_exp hp).mpr
    calc
      t ≤ 10^12 := ht
      _ ≤ (2.7:ℝ)^28 := by norm_num
      _ ≤ (exp 1)^28 := pow_le_pow_left₀ (by norm_num) (exp_one_gt_d9.le.trans' (by norm_num)) _
      _ = exp (28:ℝ) := by rw [←exp_nat_mul];norm_num
  have count_price (n : ℕ) : ((Nat.primesLE n).card:ℝ)≤500000000+Chebyshev.psi n/20 := by
    let ps:=Nat.primesLE n
    have hc : (ps.filter (fun p=>p<500000000)).card≤500000000 := by
      have sub : ps.filter (fun p=>p<500000000)⊆range 500000000 := fun p hp=>mem_range.mpr (mem_filter.mp hp).2
      simpa only [card_range] using card_le_card sub
    have each (p : ℕ) (hm:p∈ps) :
        (1:ℝ)≤(if p<500000000 then 1 else 0)+(p.log n:ℝ)*log p/20 := by
      have hp:=Nat.prime_of_mem_primesLE hm
      have hu:=Nat.le_of_mem_primesLE hm
      have hR : 1≤(p:ℝ) := by exact_mod_cast hp.one_lt.le
      by_cases small : p<500000000
      · simp only [small,ite_true,le_add_iff_nonneg_right]
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg hR)) (by norm_num)
      · have vv : (500000000:ℝ)≤p := by exact_mod_cast (by omega : 500000000≤p)
        have hl:=log_large vv
        have hlog : (1:ℝ)≤p.log n := by exact_mod_cast Nat.log_pos hp.one_lt hu
        have prod:=mul_le_mul hlog hl (by norm_num : (0:ℝ)≤20) (Nat.cast_nonneg _)
        simp only [small,ite_false,zero_add]
        linarith only [prod]
    have H:=sum_le_sum each
    rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,sum_boole] at H
    change (#ps:ℝ)≤_ at H
    rw [Chebyshev.psi_eq_sum_mul_log_prime]
    exact H.trans (add_le_add (by exact_mod_cast hc) le_rfl)
  have paid_bound (n : ℕ) :
      (paid n:ℝ)/(D:ℝ)≤(∑ p∈Nat.primesLE n,(1:ℝ)/p)+((Nat.primesLE n).card:ℝ)/D := by
    have hd : (0:ℝ)<D := by norm_num [D]
    have term (p : ℕ) (hp:p∈Nat.primesLE n) :
        ((((D-1)/p+1:ℕ):ℝ))≤(D:ℝ)*(1/(p:ℝ))+1 := by
      have pos:=(Nat.prime_of_mem_primesLE hp).pos
      have hnat : (D-1)/p*p≤D := (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)
      have hr : ((((D-1)/p:ℕ):ℝ))≤(D:ℝ)/p :=
        (le_div_iff₀ (by exact_mod_cast pos)).mpr (by exact_mod_cast hnat)
      simpa only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv,one_mul] using add_le_add hr (le_refl (1:ℝ))
    have H:=sum_le_sum term
    rw [←Nat.cast_sum] at H
    conv_rhs at H => rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one]
    apply (div_le_iff₀ hd).mpr
    rw [add_mul,div_mul_cancel₀ _ hd.ne',mul_comm _ (D:ℝ)]
    exact H
  have grid_args {k : ℕ} (lo : 10000000≤k) (hi : k<32000000) :
      90000000000≤y k ∧ y k≤10^12 ∧ 500000000≤x k ∧ sqrt (y k)=((k:ℝ)+1)/32 := by
    have a : (10000000:ℝ)≤k := by exact_mod_cast lo
    have b : (k:ℝ)+1≤32000000 := by exact_mod_cast (show k+1≤32000000 by omega)
    have lower:=pow_le_pow_left₀ (show (0:ℝ)≤10000000 by norm_num) a 2
    have up:=pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (k:ℝ)+1) b 2
    refine ⟨?_,?_,?_,?_⟩
    · unfold y;nlinarith only [lower,a]
    · unfold y;nlinarith only [up]
    · unfold x;nlinarith only [lower]
    · unfold y;rw [show ((k:ℝ)+1)^2/1024=(((k:ℝ)+1)/32)^2 by ring,Real.sqrt_sq (by positivity)]
  have grid_loss {k : ℕ} (lo : 10000000≤k) (hi : k<32000000) :
      R (y k)*(log (log (y k))-log (log (x k)))≤0.063 := by
    obtain ⟨ha,hb,hc,hs⟩:=grid_args lo hi
    have kR : (10000000:ℝ)≤k := by exact_mod_cast lo
    have kp : (0:ℝ)<k := by linarith
    have X:=log_large hc
    have Xp : 0<log (x k) := by linarith
    have Yp : 0<log (y k) := lt_of_lt_of_le (by norm_num : (0:ℝ)<20) (log_large (by linarith))
    have rat:=log_le_sub_one_of_pos (div_pos (by positivity : (0:ℝ)<(k:ℝ)+1) kp)
    rw [log_div (by positivity) kp.ne',show ((k:ℝ)+1)/k-1=1/(k:ℝ) by field_simp;ring] at rat
    have inc : log (y k)-log (x k)≤2/(k:ℝ) := by
      unfold x y
      rw [log_div (by positivity) (by norm_num),log_div (by positivity) (by norm_num),log_pow,log_pow]
      norm_num only [Nat.cast_ofNat]
      rw [div_eq_mul_inv] at rat ⊢
      linarith only [rat]
    have ll:=log_le_sub_one_of_pos (div_pos Yp Xp)
    rw [log_div Yp.ne' Xp.ne',show log (y k)/log (x k)-1=(log (y k)-log (x k))/log (x k) by field_simp] at ll
    have sqrat : ((k:ℝ)+1)/k≤1.001 := (div_le_iff₀ kp).mpr (by linarith)
    have lograt : log (y k)/log (x k)≤1.001 := by
      apply (div_le_iff₀ Xp).mpr
      have hh : 2/(k:ℝ)≤0.001 := (div_le_iff₀ kp).mpr (by linarith)
      linarith only [inc,hh,X]
    have e : log (log (y k))-log (log (x k))≤(2/(k:ℝ))/log (x k) :=
      ll.trans (div_le_div_of_nonneg_right inc Xp.le)
    unfold R
    rw [hs]
    calc
      _ ≤ (((k:ℝ)+1)/32*log (y k))*((2/k)/log (x k)) := mul_le_mul_of_nonneg_left e (by positivity)
      _ = (((k:ℝ)+1)/k)*(log (y k)/log (x k))/16 := by ring
      _ ≤ (1.001*1.001:ℝ)/16 := by gcongr
      _ ≤ _ := by norm_num

  let ceilingPsi (y : ℝ) : ℝ := if y≤640000000000 then 0.88 else 0.66
  let Smooth : Prop := ∀ y : ℝ,90000000000≤y → y≤10^12 →
    R y*(J y-log (log y)-0.57721566492)≤(Chebyshev.psi y-y)/sqrt y+0.049
  let Endpoints : Prop := ∀ y : ℝ,90000000000≤y → y≤10^12 →
    Chebyshev.psi y-y≤ceilingPsi y*sqrt y
  let Correction : Prop := ∀ y : ℝ,90000000000≤y → y≤10^12 →
    R y*(0.31571845212-higher ⌊y⌋₊)≤0.965
  have accounting {X Y d u : ℝ} (hY : 90000000000≤Y) (hY' : Y≤10^12)
      (hd : 0≤d) (hu : sqrt Y≤u)
      (hf : R Y*(J Y-log (log Y)-0.57721566492)≤(Chebyshev.psi Y-Y)/sqrt Y+0.049)
      (power : R Y*(0.31571845212-higher ⌊Y⌋₊)≤0.965)
      (hpsi : Chebyshev.psi Y-Y≤d*sqrt Y)
      (hgrid : R Y*(log (log Y)-log (log X))≤0.063)
      (numeric : d+0.049+0.965+0.063 +
        u*28*(500000000+(u^2+d*u)/20)/(2^64:ℝ)≤2) :
      (paid ⌊Y⌋₊:ℝ)/(D:ℝ)≤log (log X)+0.2614972128+2/R Y := by
    have py : 0<Y := by linarith
    have pr : 0<sqrt Y := sqrt_pos.mpr py
    have hL : 0<log Y := log_pos (by linarith)
    have pos : 0<R Y := mul_pos pr hL
    have uq : Y≤u^2 := (sq_sqrt py.le).symm.le.trans (pow_le_pow_left₀ pr.le hu 2)
    have Rcap : R Y≤u*28 := mul_le_mul hu (log_small hY' py) hL.le (pr.le.trans hu)
    have mid:=hf.trans (add_le_add ((div_le_iff₀ pr).mpr hpsi) le_rfl)
    have hpi:=count_price ⌊Y⌋₊
    rw [←Chebyshev.psi_eq_psi_coe_floor Y] at hpi
    have pd:=mul_le_mul_of_nonneg_left hu hd
    have cnt : ((Nat.primesLE ⌊Y⌋₊).card:ℝ)≤500000000+(u^2+d*u)/20 := by
      linarith only [hpi,hpsi,uq,pd]
    have hweight:=paid_bound ⌊Y⌋₊
    change (paid ⌊Y⌋₊:ℝ)/D ≤ S Y+((Nat.primesLE ⌊Y⌋₊).card:ℝ)/D at hweight
    have delta : R Y*((paid ⌊Y⌋₊:ℝ)/D-S Y) ≤ u*28*(500000000+(u^2+d*u)/20)/(2^64:ℝ) := by
      apply (mul_le_mul_of_nonneg_left ((sub_le_iff_le_add').mpr hweight) pos.le).trans
      rw [show (D:ℝ)=2^64 by norm_num [D],←mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul Rcap cnt (Nat.cast_nonneg _) (by linarith only [pos.le,Rcap])) (by norm_num)
    have main : R Y*((paid ⌊Y⌋₊:ℝ)/D-log (log X)-0.2614972128)≤2 := by
      unfold J at mid
      linarith only [delta,mid,power,hgrid,numeric]
    have quotient : (paid ⌊Y⌋₊:ℝ)/D-log (log X)-0.2614972128≤2/R Y :=
      (le_div_iff₀ pos).mpr (by simpa only [mul_comm] using main)
    linarith only [quotient]
  have high_of_three (smooth : Smooth) (points : Endpoints) (correction : Correction) (k : ℕ) (lo : 10000000≤k) (hi : k<32000000) :
      (paid ((k+1)^2/1024):ℝ)/(2^64:ℝ) ≤ log (log (x k))+0.2614972128+
          2/((((k:ℝ)+1)/32)*log (y k)) := by
    obtain ⟨hY,hY',_,hr⟩:=grid_args lo hi
    have hc:=points (y k) hY hY'
    have p : 0<y k := by linarith
    have hfl : ⌊y k⌋₊=(k+1)^2/1024 := by
      rw [show y k=((((k+1)^2:ℕ):ℝ)/(1024:ℕ)) by unfold y;push_cast;ring]
      exact (Nat.floor_div_natCast ((((k+1)^2:ℕ):ℝ)) 1024).trans (by rw [Nat.floor_natCast])
    have core : (paid ⌊y k⌋₊:ℝ)/(D:ℝ) ≤ log (log (x k))+0.2614972128+2/R (y k) := by
      by_cases low : y k≤640000000000
      · simp only [ceilingPsi,if_pos low] at hc
        have hroot : sqrt (y k)≤800000 := (sqrt_le_iff).mpr ⟨by norm_num,by norm_num;exact low⟩
        exact accounting hY hY' (by norm_num : (0:ℝ)≤0.88) hroot (smooth _ hY hY') (correction _ hY hY') hc (grid_loss lo hi) (by norm_num)
      · simp only [ceilingPsi,if_neg low] at hc
        have hroot : sqrt (y k)≤1000000 := (sqrt_le_iff).mpr ⟨by norm_num,by norm_num at hY' ⊢;exact hY'⟩
        exact accounting hY hY' (by norm_num : (0:ℝ)≤0.66) hroot (smooth _ hY hY') (correction _ hY hY') hc (grid_loss lo hi) (by norm_num)
    rw [hfl] at core
    dsimp only [R] at core
    rw [hr] at core
    simpa only [D,Nat.cast_pow,Nat.cast_ofNat] using core
  change Smooth at hS
  change Endpoints at hE
  change Correction at hP
  intro k _ hk hlow
  have h:=high_of_three hS hE hP k (by omega) hk
  simpa only [paid,D,x,y,Nat.primesLE,Nat.primesBelow,Nat.succ_eq_add_one,Nat.cast_pow,Nat.cast_ofNat] using h
