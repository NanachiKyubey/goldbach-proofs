import Mathlib
import Conjectures.Cuts.Taskf3d6edc1fd081a479fa48cd1
import Conjectures.Cuts.Taske288f69a0908d43f9d978ed2

-- The common-prime rectangle argument adapts the proof of
-- Task5cb3098372a5371e46637fae from Goldbach Research under Apache-2.0.
-- The exponent cutoff here is half the binary logarithm of the window start.
open Finset

-- child 1 zh: 在倍增区间的奇数上，两段指数的素数表示次数之差的平方和至多为 X。
-- child 1 en: On odd targets in each sufficiently large dyadic interval, the squared differences between the two band counts sum to at most X.
-- child 2 zh: 在相同区间上，两段指数合并后的素数表示次数的四次方和至多为 X 的某个固定常数倍。
-- child 2 en: The fourth powers of the total representation counts across both exponent bands sum to at most a fixed multiple of X.
theorem Conjectures.Cuts.Cutff08b0041c0ea9bd6d7e0383
    (contrast : by
      classical
      exact ∃ T : ℕ, ∀ X ≥ T,
        let L := Nat.log 2 X / 2
        let U := (Finset.Ico X (2*X)).filter Odd
        let a := fun n : ℕ => ((Finset.Icc 1 (L/2)).filter (fun e => Nat.Prime (n-2^e))).card
        let b := fun n : ℕ => ((Finset.Icc (L/2+1) L).filter (fun e => Nat.Prime (n-2^e))).card
        (∑ n ∈ U, ((a n:ℝ) - (b n:ℝ))^2) ≤ (X:ℝ))
    (fourth : by
      classical
      exact ∃ D : ℝ, 0 < D ∧ ∃ T : ℕ, ∀ X ≥ T,
        let L := Nat.log 2 X / 2
        let U := (Finset.Ico X (2*X)).filter Odd
        let a := fun n : ℕ => ((Finset.Icc 1 (L/2)).filter (fun e => Nat.Prime (n-2^e))).card
        let b := fun n : ℕ => ((Finset.Icc (L/2+1) L).filter (fun e => Nat.Prime (n-2^e))).card
        ((∑ n ∈ U, (a n+b n)^4 : ℕ):ℝ) ≤ D*(X:ℝ)) : (∃ (x1 : ℝ) (x2 : ℝ),   (0 : ℝ) < x1 ∧     (0 : ℝ) < x2 ∧       ∃ (x3 : ℕ),         ∀ x4 ≥ x3,           have x6 : ℕ := Nat.log (2 : ℕ) x4 / (2 : ℕ);           have x7 : Finset ℕ := Finset.Icc (1 : ℕ) (x6 / (2 : ℕ));           have x8 : Finset ℕ := Finset.Icc (x6 / (2 : ℕ) + (1 : ℕ)) x6;           have x9 : Finset ℕ := Finset.filter Odd (Finset.Ico x4 ((2 : ℕ) * x4));           have x10 : ℕ → ℕ → ℕ := fun (x10 x11 : ℕ) => ∑ x12 ∈ Finset.powersetCard x10 x7, ∑ x13 ∈ Finset.powersetCard x11 x8, {x14 ∈ x9 | ∀ x15 ∈ x12 ∪ x13, Nat.Prime (x14 - (2 : ℕ) ^ x15)}.card;           x1 * ↑x4 ≤ ↑(x10 (1 : ℕ) (1 : ℕ)) ∧ ↑(x10 (1 : ℕ) (1 : ℕ) + (2 : ℕ) * x10 (2 : ℕ) (1 : ℕ) + (2 : ℕ) * x10 (1 : ℕ) (2 : ℕ) + (4 : ℕ) * x10 (2 : ℕ) (2 : ℕ)) ≤ x2 * ↑x4) := by
  classical
  have truncatedMass : (by
    classical
    exact ∃ T : ℕ, ∀ X ≥ T,
      (0.68:ℝ) * X ≤ ((∑ n ∈ (Ico X (2*X)).filter Odd,
        ((Icc 1 (Nat.log 2 X / 2)).filter (fun e => Nat.Prime (n-2^e))).card : ℕ) : ℝ)) := by
    classical
    have hlo := Chebyshev.tendsto_theta_div_atTop.eventually_const_lt
      (by norm_num : (0.999 : ℝ) < 1)
    have hhi := Chebyshev.tendsto_theta_div_atTop.eventually_lt_const
      (by norm_num : (1 : ℝ) < 1.001)
    obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp (hlo.and hhi)
    obtain ⟨T, hT⟩ := exists_nat_ge t
    obtain ⟨v, hv⟩ := Filter.eventually_atTop.mp
      (Real.tendsto_log_atTop.eventually_gt_atTop (100 : ℝ))
    obtain ⟨V, hV⟩ := exists_nat_ge v
    refine ⟨max (max T V) 1000000, ?_⟩
    intro X hX
    have hbig : 1000000 ≤ X := by omega
    have xpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hlog := hv (X : ℝ) (hV.trans (Nat.cast_le.mpr (by omega)))
    have h2 : Real.log 2 ≤ 0.7 := Real.log_two_lt_d9.le.trans (by norm_num)
    let K := X / 1000
    let B := 2*X - K - 1
    let P := Nat.primesLE B \ Nat.primesLE X
    let L := Nat.log 2 X / 2
    let E := Icc 1 L
    have hKB : B + K + 1 = 2*X := by dsimp [B,K]; omega
    have hXB : X ≤ B := by dsimp [B,K]; omega
    have hB2X : B ≤ 2*X := by omega
    have hK : 1000 * K ≤ X := by dsimp [K]; omega
    have bpos := xpos.trans_le (Nat.cast_le.mpr hXB : (X : ℝ) ≤ B)
    have primes {p : ℕ} (hp : p ∈ P) : X < p ∧ p ≤ B ∧ p.Prime := by
      obtain ⟨hb,hx⟩ := mem_sdiff.mp hp
      obtain ⟨hb,prime⟩ := Nat.mem_primesLE.mp hb
      exact ⟨lt_of_not_ge (fun h => hx (Nat.mem_primesLE.mpr ⟨h,prime⟩)),hb,prime⟩
    have htX := (div_lt_iff₀ xpos).mp (ht (X:ℝ) (hT.trans (Nat.cast_le.mpr (by omega)))).2
    have htB := (lt_div_iff₀ bpos).mp (ht (B:ℝ) (hT.trans (Nat.cast_le.mpr (by omega)))).1
    have htheta : (∑ p ∈ P, Real.log (p:ℝ)) = Chebyshev.theta (B:ℝ) - Chebyshev.theta (X:ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
      exact eq_sub_of_add_eq (sum_sdiff (Nat.primesLE_mono hXB))
    have hbridge : (B:ℝ) + K + 1 = 2*X := by exact_mod_cast hKB
    have hsmall : 1000*(K:ℝ) ≤ X := by exact_mod_cast hK
    have hwide : (1000000:ℝ) ≤ X := by exact_mod_cast hbig
    have hmass : (0.995:ℝ)*X ≤ ∑ p ∈ P, Real.log (p:ℝ) := by
      rw [htheta]
      linarith only [htB,htX,hbridge,hsmall,hwide]
    have hlogB : Real.log (2*(X:ℝ)) ≤ 1.01 * Real.log X := by
      rw [Real.log_mul (by norm_num) xpos.ne']
      linarith only [h2,hlog]
    have primecount : (0.98:ℝ)*X ≤ (P.card:ℝ) * Real.log X := by
      have hup : (∑ p ∈ P, Real.log (p:ℝ)) ≤ ∑ _p ∈ P, 1.01 * Real.log X := by
        apply sum_le_sum
        intro p hp
        obtain ⟨_,hb,pr⟩ := primes hp
        exact (Real.log_le_log (Nat.cast_pos.mpr pr.pos)
          ((Nat.cast_le.mpr hb).trans (show (B:ℝ) ≤ 2*X by exact_mod_cast hB2X))).trans hlogB
      rw [sum_const, nsmul_eq_mul] at hup
      linarith only [hmass,hup,xpos]
    have hEcard : E.card = L := by simp [E]
    have exponents : (0.70:ℝ) * Real.log X ≤ E.card := by
      have hpow : (X:ℝ) ≤ (2:ℝ)^(Nat.log 2 X + 1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two X).le
      have hh := Real.log_le_log xpos hpow
      rw [Real.log_pow] at hh
      have hround : (Nat.log 2 X : ℝ) + 1 ≤ 2*(L:ℝ) + 2 := by
        exact_mod_cast (show Nat.log 2 X + 1 ≤ 2*L+2 by dsimp [L]; omega)
      push_cast at hh
      have hmul := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (Nat.log 2 X : ℝ)+1 by positivity)
      rw [hEcard]
      linarith only [hh,hround,hmul,hlog]
    have rectangle : (0.686:ℝ)*X ≤ (P.card:ℝ)*E.card := by
      apply (mul_le_mul_iff_right₀ (show 0 < Real.log (X:ℝ) by linarith only [hlog])).mp
      have hm := mul_le_mul exponents primecount (by positivity) (by positivity)
      convert hm using 1 <;> ring
    let U := (Ico X (2*X)).filter Odd
    let R := fun n : ℕ => E.filter (fun e => Nat.Prime (n-2^e))
    have count : P.card * E.card ≤ ∑ n ∈ U, (R n).card := by
      rw [← card_product, ← card_sigma]
      let f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun pe => ⟨pe.1+2^pe.2,pe.2⟩
      refine card_le_card_of_injOn f ?_ ?_
      · rintro ⟨p,e⟩ hm
        obtain ⟨hp,he⟩ := mem_product.mp hm
        obtain ⟨hpx,hpb,pr⟩ := primes hp
        obtain ⟨he1,heL⟩ := mem_Icc.mp he
        have he2 : 2*e ≤ Nat.log 2 X := by dsimp [L] at heL; omega
        have hs := (Nat.le_log_iff_pow_le Nat.one_lt_two (show X ≠ 0 by omega)).mp he2
        rw [Nat.mul_comm 2 e, pow_mul] at hs
        have shift : 2^e ≤ K := by
          by_contra hn
          have hlt : X < 1000 * 2^e := by dsimp [K] at hn; omega
          have hbase : 1000 ≤ 2^e := by dsimp [K] at hn; omega
          nlinarith only [hs,hlt,Nat.mul_le_mul_right (2^e) hbase]
        have hodd := (pr.odd_of_ne_two (by omega)).add_even
          (show Even (2^e) from Nat.even_pow.mpr ⟨even_two,by omega⟩)
        have left : X ≤ p+2^e := hpx.le.trans (Nat.le_add_right p (2^e))
        have right : p+2^e < 2*X := by omega
        have hn : p+2^e ∈ U := mem_filter.mpr ⟨mem_Ico.mpr ⟨left,right⟩,hodd⟩
        have hr : e ∈ R (p+2^e) := mem_filter.mpr ⟨he,by simpa using pr⟩
        exact mem_sigma.mpr ⟨hn,hr⟩
      · rintro ⟨p,e⟩ _ ⟨q,d⟩ _ eq
        have hn : p + 2^e = q + 2^d := congrArg (fun y : (Σ _ : ℕ, ℕ) => y.1) eq
        have he : e = d := congrArg (fun y : (Σ _ : ℕ, ℕ) => y.2) eq
        exact Prod.ext (by rw [he] at hn; exact Nat.add_right_cancel hn) he
    have hc : (P.card:ℝ)*E.card ≤ ((∑ n ∈ U, (R n).card : ℕ):ℝ) := by exact_mod_cast count
    change _ ≤ ((∑ n ∈ U, (R n).card : ℕ):ℝ)
    linarith only [hc,rectangle,xpos]
  obtain ⟨T₀, mass⟩ := truncatedMass
  obtain ⟨T₁, balance⟩ := contrast
  obtain ⟨D,hD,T₂,moment⟩ := fourth
  refine ⟨1/200,D,by norm_num,hD,max 100 (max T₀ (max T₁ T₂)),?_⟩
  intro X hX
  let L := Nat.log 2 X / 2
  let A := Icc 1 (L/2)
  let B := Icc (L/2+1) L
  let U := (Ico X (2*X)).filter Odd
  let G := fun n : ℕ => A.filter (fun e => Nat.Prime (n-2^e))
  let F := fun n : ℕ => B.filter (fun e => Nat.Prime (n-2^e))
  let a := fun n : ℕ => (G n).card
  let b := fun n : ℕ => (F n).card
  let K := fun i j : ℕ => ∑ s ∈ A.powersetCard i, ∑ t ∈ B.powersetCard j,
    (U.filter (fun n => ∀ e ∈ s ∪ t, Nat.Prime (n-2^e))).card
  have hsub (n : ℕ) (_ : n ∈ U) : G n ⊆ A ∧ F n ⊆ B :=
    ⟨Finset.filter_subset _ _,Finset.filter_subset _ _⟩
  have mix (i j : ℕ) : (∑ n ∈ U, (a n).choose i*(b n).choose j) = K i j := by
    change (∑ n ∈ U, (G n).card.choose i*(F n).card.choose j) = _
    rw [Conjectures.Cuts.Taskf3d6edc1fd081a479fa48cd1 U A B G F i j hsub]
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro t ht
    apply congrArg Finset.card
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn,hsn,htn⟩
      refine ⟨hn,?_⟩
      intro e he
      rcases Finset.mem_union.mp he with h|h
      · exact (Finset.mem_filter.mp (hsn h)).2
      · exact (Finset.mem_filter.mp (htn h)).2
    · rintro ⟨hn,h⟩
      refine ⟨hn,?_,?_⟩
      · intro e he
        exact Finset.mem_filter.mpr ⟨(Finset.mem_powersetCard.mp hs).1 he,h e (Finset.mem_union_left _ he)⟩
      · intro e he
        exact Finset.mem_filter.mpr ⟨(Finset.mem_powersetCard.mp ht).1 he,h e (Finset.mem_union_right _ he)⟩
  have first := mix 1 1
  simp only [Nat.choose_one_right] at first
  have second := Conjectures.Cuts.Taske288f69a0908d43f9d978ed2 U a b
  dsimp only at second
  simp_rw [mix] at second
  change (1/200:ℝ)*X ≤ (K 1 1:ℝ) ∧ _ ≤ D*(X:ℝ)
  have hX100 : 100 ≤ X := by omega
  have hraw := mass X (by omega)
  have hbal := balance X (by omega)
  have hfour := moment X (by omega)
  change (∑ n ∈ U, ((a n:ℝ)-(b n:ℝ))^2) ≤ (X:ℝ) at hbal
  change ((∑ n ∈ U, (a n+b n)^4 : ℕ):ℝ) ≤ D*(X:ℝ) at hfour
  constructor
  · have split_count (n : ℕ) : ((Icc 1 L).filter (fun e => Nat.Prime (n-2^e))).card =
        a n + b n := by
      have hab : Icc 1 L = A ∪ B := by
        ext e
        simp only [A,B,mem_union,mem_Icc]
        omega
      have hd : Disjoint (G n) (F n) := by
        apply disjoint_left.mpr
        intro e he hf
        have hl := (mem_Icc.mp (mem_filter.mp he).1).2
        have hr := (mem_Icc.mp (mem_filter.mp hf).1).1
        omega
      rw [hab,filter_union]
      exact card_union_of_disjoint hd
    change (0.68:ℝ)*X ≤ ((∑ n ∈ U, ((Icc 1 L).filter (fun e => Nat.Prime (n-2^e))).card : ℕ):ℝ) at hraw
    simp_rw [split_count] at hraw
    push_cast at hraw
    have half : U.card ≤ (Ico (X/2) X).card := by
      apply card_le_card_of_injOn (fun n : ℕ => n/2)
      · intro n hn
        obtain ⟨hn,_⟩ := mem_filter.mp hn
        obtain ⟨lo,hi⟩ := mem_Ico.mp hn
        change n/2 ∈ Ico (X/2) X
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      · intro n hn m hm he
        obtain ⟨u,hu⟩ := (mem_filter.mp hn).2
        obtain ⟨v,hv⟩ := (mem_filter.mp hm).2
        change n/2=m/2 at he
        omega
    rw [Nat.card_Ico] at half
    have oddSize : 2*(U.card:ℝ) ≤ (X:ℝ)+1 := by
      exact_mod_cast (show 2*U.card ≤ X+1 by omega)
    have per (n : ℕ) : 3*((a n:ℝ)+(b n:ℝ)) ≤
        (((a n:ℝ)-(b n:ℝ))^2 + 4*((a n:ℝ)*(b n:ℝ))) + 2 := by
      by_cases small : a n + b n ≤ 1
      · have h : (a n:ℝ)+(b n:ℝ) ≤ 1 := by exact_mod_cast small
        nlinarith only [mul_nonneg (show 0 ≤ 1-((a n:ℝ)+(b n:ℝ)) by linarith)
          (show 0 ≤ 2-((a n:ℝ)+(b n:ℝ)) by linarith)]
      · have h : (2:ℝ) ≤ (a n:ℝ)+(b n:ℝ) := by exact_mod_cast (show 2 ≤ a n+b n by omega)
        nlinarith only [mul_nonneg (show 0 ≤ (a n:ℝ)+(b n:ℝ)-1 by linarith)
          (show 0 ≤ (a n:ℝ)+(b n:ℝ)-2 by linarith)]
    have summed := sum_le_sum (s := U) (fun n _ => per n)
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at summed
    have one : (∑ n ∈ U, (a n:ℝ)*(b n:ℝ)) = (K 1 1:ℝ) := by exact_mod_cast first
    have large : (100:ℝ) ≤ X := by exact_mod_cast hX100
    simp only [sum_add_distrib] at hraw
    linarith only [summed,one,large,hraw,hbal,oddSize]
  · change ((K 1 1 + 2*K 2 1 + 2*K 1 2 + 4*K 2 2:ℕ):ℝ) ≤ _
    rw [← second]
    apply le_trans _ hfour
    exact_mod_cast (show (∑ n ∈ U, (a n*b n)^2) ≤ ∑ n ∈ U, (a n+b n)^4 from by
      apply sum_le_sum
      intro n _
      calc
        (a n*b n)^2 ≤ ((a n+b n)*(a n+b n))^2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _)) _
        _ = (a n+b n)^4 := by ring)
