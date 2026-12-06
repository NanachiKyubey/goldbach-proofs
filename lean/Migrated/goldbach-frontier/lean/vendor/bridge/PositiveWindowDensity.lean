import MovingGoldbachDensity
import ShiftedPairSieve
import ShortMultiplierMoment

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- The target proportion obtained from the translated upper sieve and
the second moment of the odd-prime multiplier in the target interval. -/
noncomputable def positiveWindowFraction : ℝ :=
  1/(1024*(8*294960 : ℝ)^2*(500*(Real.exp 1)^2))

theorem positiveWindowFraction_pos : 0 < positiveWindowFraction := by
  unfold positiveWindowFraction
  positivity

theorem density_from_local_second_moment (S : Finset ℕ) (F : ℕ → ℝ)
    {W B C : ℝ} (hW : 0 < W) (hB : 0 < B) (hC : 0 < C)
    (hsize : (S.card : ℝ) ≤ 2*W) (hmean : W/16 ≤ ∑ Y ∈ S, F Y)
    (hcap : ∀ Y ∈ S, F Y ≤ B*oddPrimeMultiplier Y)
    (hsecond : ∑ Y ∈ S, (oddPrimeMultiplier Y)^2 ≤ C*W) :
    W/(1024*B^2*C) ≤ ((S.filter (fun Y => 1/64 ≤ F Y)).card : ℝ) := by
  let G := S.filter (fun Y => 1/64 ≤ F Y)
  have hG : G ⊆ S := filter_subset ..
  have hbad : ∑ Y ∈ S \ G, F Y ≤ W/32 := calc
    _ ≤ ∑ _Y ∈ S \ G, (1/64 : ℝ) := by
      apply sum_le_sum
      intro Y hY
      obtain ⟨hs,hg⟩ := mem_sdiff.mp hY
      exact (lt_of_not_ge (fun h => hg (mem_filter.mpr ⟨hs,h⟩))).le
    _ = ((S \ G).card : ℝ)*(1/64) := by simp
    _ ≤ (2*W)*(1/64) := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hsize) (by norm_num)
    _ = _ := by ring
  have hcapG : ∑ Y ∈ G, F Y ≤ B*∑ Y ∈ G, oddPrimeMultiplier Y := by
    rw [mul_sum]
    exact sum_le_sum fun Y hY => hcap Y (hG hY)
  have hmass : W/32 ≤ B*∑ Y ∈ G, oddPrimeMultiplier Y := by
    linarith only [sum_sdiff (f := F) hG,hmean,hcapG,hbad]
  have hlocal : (∑ Y ∈ G, oddPrimeMultiplier Y)^2 ≤ (G.card : ℝ)*(C*W) :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => sq_nonneg _)).trans hsecond) (Nat.cast_nonneg _))
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ W/32) hmass 2
  rw [mul_pow] at hsq
  have h := hsq.trans (mul_le_mul_of_nonneg_left hlocal (sq_nonneg B))
  change W/(1024*B^2*C) ≤ (G.card : ℝ)
  apply (div_le_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_left₀ hW).mp
  nlinarith only [h]

private theorem confined_pairs_le_shifted {X Y : ℕ} {W : ℝ} (hX : 0 < X) (hW : 0 ≤ W) :
    (progressionLocalPrimePairs 1 1 1 (W/X) X Y).card ≤
      ((Ioc (X/2) (X/2+⌈W⌉₊)).filter (fun p => p.Prime ∧ (Y-p).Prime)).card := by
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hend : (1+W/X)*(X : ℝ) = X+W := by rw [add_mul,one_mul,div_mul_cancel₀ _ hx.ne']
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨p,r⟩ he
    obtain ⟨⟨hpl,hpu,hp,_⟩,⟨_,_,hr,_⟩,hs⟩ :=
      (mem_progressionLocalPrimePairs (div_nonneg hW hx.le)).mp he
    rw [hend] at hpu
    have hl : X < 2*p := by exact_mod_cast (show (X : ℝ) < 2*p by linarith only [hpl])
    have ht : 2*p ≤ X+⌈W⌉₊ := by
      exact_mod_cast (show 2*(p : ℝ) ≤ (X : ℝ)+⌈W⌉₊ by linarith only [hpu,Nat.le_ceil W])
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp; omega,by dsimp; omega⟩,hp,
      by change (Y-p).Prime; simpa [← hs] using hr⟩
  · rintro ⟨p,r⟩ he ⟨s,t⟩ hf hfst
    have heq : p+r = Y := (mem_filter.mp he).2
    have hfq : s+t = Y := (mem_filter.mp hf).2
    change p = s at hfst
    exact Prod.ext hfst (by omega)

/-- A translated-interval sieve bound on every single positive target in the half window. -/
theorem confined_pairs_normalized_cap {X Y : ℕ} {W : ℝ} (hX : 4 ≤ X) (hYpos : 0 < Y)
    (hlog : 256 ≤ Real.log X) (hroot : Real.sqrt X ≤ W) :
    ((progressionLocalPrimePairs 1 1 1 (W/X) X Y).card : ℝ)*((Real.log X)^2/W) ≤
      (8*294960)*oddPrimeMultiplier Y := by
  let N := ⌈W⌉₊
  let L := Real.log (X : ℝ)
  let M := Real.log (N : ℝ)
  let F (Y : ℕ) : ℝ := (progressionLocalPrimePairs 1 1 1 (W/X) X Y).card
  let R := L^2/W
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hL : 0 < L := by dsimp [L]; linarith only [hlog]
  have hsqrt := Real.sqrt_pos.mpr hx
  have hW : 0 < W := hsqrt.trans_le hroot
  have hn := Nat.le_ceil W
  have hone : 1 ≤ W := (Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ X by omega))).trans hroot
  have hnle : (N : ℝ) ≤ 2*W := by
    have ht := Nat.ceil_lt_add_one hW.le
    dsimp only [N]
    linarith only [ht,hone]
  have half : L/2 ≤ M := by
    rw [← Real.log_sqrt hx.le]
    exact Real.log_le_log hsqrt (hroot.trans hn)
  have hMlarge : 128 ≤ M := by dsimp only [L] at half; linarith only [half,hlog]
  have hM : 0 < M := by linarith
  have hR : 0 < R := by dsimp [R]; positivity
  have hscale : ((N : ℝ)/M^2)*R ≤ 8 := by
    have hl2 : L^2 ≤ 4*M^2 := calc
      _ ≤ (2*M)^2 := pow_le_pow_left₀ hL.le (by linarith only [half]) 2
      _ = _ := by ring
    have h := mul_le_mul hnle hl2 (sq_nonneg _) (by positivity : 0 ≤ 2*W)
    dsimp only [R]
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith only [h]
  have hcnt : F Y ≤ 294960*oddPrimeMultiplier Y*N/M^2 :=
    (Nat.cast_le.mpr (confined_pairs_le_shifted (by omega : 0 < X) hW.le)).trans
      (shifted_prime_pair_count_upper Y (X/2) N hYpos hMlarge)
  have hmu : 0 ≤ oddPrimeMultiplier Y := zero_le_one.trans (one_le_oddPrimeMultiplier Y)
  calc
    _ ≤ (294960*oddPrimeMultiplier Y*N/M^2)*R := mul_le_mul_of_nonneg_right hcnt hR.le
    _ = (294960*oddPrimeMultiplier Y)*((N/M^2)*R) := by ring
    _ ≤ (294960*oddPrimeMultiplier Y)*8 := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring

/-- The transfer from a lower count of half-window primes uses a second
moment and a sieve on translated intervals of length comparable to the window. -/
theorem positive_window_density_of_prime_count {X : ℕ} {W : ℝ} (hX : 4 ≤ X)
    (hlog : 256 ≤ Real.log X) (hroot : Real.sqrt X ≤ W) (htop : W ≤ X)
    (hpop : W/(4*Real.log X) ≤ ((progressionPairPrimes 1 1 (W/X) X).card : ℝ)) :
    positiveWindowFraction*W ≤ ((movingMultiplicityTargets 1 1 1 X W
      (W/(64*(Real.log X)^2))).card : ℝ) := by
  let N := ⌈W⌉₊
  let L := Real.log (X : ℝ)
  let S := progressionTargetWindow 1 1 1 (W/X) X
  let F (Y : ℕ) : ℝ := (progressionLocalPrimePairs 1 1 1 (W/X) X Y).card
  let P := progressionPairPrimes 1 1 (W/X) X
  let R := L^2/W
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hL : 0 < L := by dsimp [L]; linarith only [hlog]
  have hsqrt := Real.sqrt_pos.mpr hx
  have hW : 0 < W := hsqrt.trans_le hroot
  have hn := Nat.le_ceil W
  have hone : 1 ≤ W := (Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ X by omega))).trans hroot
  have hnle : (N : ℝ) ≤ 2*W := by
    have ht := Nat.ceil_lt_add_one hW.le
    dsimp only [N]
    linarith only [ht,hone]
  have hend : (1+W/X)*(X : ℝ) = X+W := by rw [add_mul,one_mul,div_mul_cancel₀ _ hx.ne']
  have sub : S ⊆ Ioc X (X+N) := by
    intro Y hY
    obtain ⟨hl,hu,_,_⟩ := (mem_progressionTargetWindow (div_nonneg hW.le hx.le)).mp hY
    rw [hend] at hu
    exact mem_Ioc.mpr ⟨hl, by exact_mod_cast (show (Y : ℝ) ≤ (X : ℝ)+N by
      dsimp only [N]; linarith only [hu,hn])⟩
  have hsize : (S.card : ℝ) ≤ 2*W := by
    have h := card_le_card sub
    rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at h
    exact (Nat.cast_le.mpr h).trans hnle
  have hmean : W/16 ≤ ∑ Y ∈ S, F Y*R := by
    have hp : W/4 ≤ (P.card : ℝ)*L := (div_le_iff₀ hL).mp
      (show W/4/L ≤ (P.card : ℝ) by rw [div_div]; exact hpop)
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ W/4) hp 2
    rw [← sum_mul,show (∑ Y ∈ S, F Y) = (P.card : ℝ)*P.card from
      progression_local_pairs_total 1 1 1 (div_nonneg hW.le hx.le) hX]
    dsimp only [R]
    rw [mul_div_assoc', le_div_iff₀ hW]
    nlinarith only [hs]
  have cap (Y : ℕ) (hY : Y ∈ S) : F Y*R ≤ (8*294960)*oddPrimeMultiplier Y :=
    confined_pairs_normalized_cap hX (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (sub hY)).1) hlog hroot
  have hsecond := (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
    (square_root_window_multiplier_moment hX hroot htop)
  have hd := density_from_local_second_moment S (fun Y => F Y*R) hW
    (by norm_num : (0 : ℝ) < 8*294960) (by positivity : 0 < 500*(Real.exp 1)^2)
    hsize hmean cap hsecond
  calc
    _ = W/(1024*(8*294960)^2*(500*(Real.exp 1)^2)) := by dsimp [positiveWindowFraction]; ring
    _ ≤ _ := hd
    _ ≤ _ := Nat.cast_le.mpr (card_le_card (by
      intro Y hY
      obtain ⟨hS,hF⟩ := mem_filter.mp hY
      refine mem_filter.mpr ⟨hS,(div_le_iff₀ (by positivity : 0 < 64*L^2)).mpr ?_⟩
      change 1/64 ≤ F Y*(L^2/W) at hF
      rw [← mul_div_assoc,le_div_iff₀ hW] at hF
      change W ≤ F Y*(64*L^2)
      linarith only [hF]))

/-- Under the Dirichlet zero-line hypothesis, a fixed proportion of every
admissible physical window attains its own local Goldbach multiplicity scale. -/
theorem positive_moving_window_goldbach_density (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ (X : ℕ) (W : ℝ), 4 ≤ X → 256 ≤ Real.log X → W ≤ X →
      C*Real.sqrt X*Real.log (2*(X : ℝ))^2 ≤ W →
      positiveWindowFraction*W ≤ ((movingMultiplicityTargets 1 1 1 X W
        (W/(64*(Real.log X)^2))).card : ℝ) := by
  obtain ⟨C,hC,h₄⟩ := grh_progression_pair_primes_lower_four H
  let C' := max 2 C
  have hC' : 2 ≤ C' := le_max_left ..
  refine ⟨C',hC',?_⟩
  intro X W hX hlog htop hw
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hL : 0 < Real.log X := by linarith
  have hlog' : 1 ≤ Real.log (2*(X : ℝ)) := by
    rw [Real.log_mul (by norm_num) hx.ne']
    linarith only [hlog,Real.log_two_gt_d9]
  have hroot : Real.sqrt X ≤ W := calc
    _ ≤ C'*Real.sqrt X := le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith only [hC'])
    _ ≤ C'*Real.sqrt X*Real.log (2*(X : ℝ))^2 := le_mul_of_one_le_right
      (mul_nonneg (by linarith only [hC']) (Real.sqrt_nonneg _)) (one_le_pow₀ hlog')
    _ ≤ _ := hw
  have hW : 0 < W := (Real.sqrt_pos.mpr hx).trans_le hroot
  have hbnd : C*((1 : ℕ).totient : ℝ)*Real.sqrt X*Real.log (2*(1 : ℝ)*X)^2 ≤
      W/X*(X : ℝ) := by
    simp only [Nat.totient_one,Nat.cast_one,mul_one,div_mul_cancel₀ _ hx.ne']
    apply le_trans _ hw
    dsimp only [C']
    gcongr
    exact le_max_right ..
  have h := h₄ X 1 1 (W/X) hX (by decide) (by decide) (div_pos hW hx) ((div_le_one hx).mpr htop)
    (by simpa only [Nat.cast_one] using hbnd)
  simp only [Nat.totient_one,Nat.cast_one,mul_one] at h
  apply positive_window_density_of_prime_count hX hlog hroot htop
  rw [← div_div,div_le_iff₀ hL]
  apply le_trans _ h
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hx.ne']

/-- In every sufficiently large interval of width `D √X log² X`, a fixed
positive fraction of its length counts distinct even targets each having at
least `√X` confined ordered Goldbach representations. -/
theorem positive_sqrt_window_goldbach_density (H : DirichletLZerosOnLine) :
    ∃ D : ℝ, 0 < D ∧ ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ X ≥ T,
      let W := D*Real.sqrt X*(Real.log X)^2
      c*W ≤ ((movingMultiplicityTargets 1 1 1 X W (Real.sqrt X)).card : ℝ) := by
  obtain ⟨C,hC,h⟩ := positive_moving_window_goldbach_density H
  let D := max 64 (4*C)
  have hD₆₄ : 64 ≤ D := le_max_left ..
  have hD : 0 < D := lt_of_lt_of_le (by norm_num : (0 : ℝ)<64) hD₆₄
  obtain ⟨U,hU⟩ := exists_nat_ge (Real.exp (48*D))
  refine ⟨D,hD,positiveWindowFraction,positiveWindowFraction_pos,max 4 U,?_⟩
  intro X hX
  have h4 := (le_max_left 4 U).trans hX
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  let L := Real.log (X : ℝ)
  let W := D*Real.sqrt X*L^2
  have hbig : 48*D ≤ L := (Real.le_log_iff_exp_le hx).mpr
    (hU.trans (Nat.cast_le.mpr ((le_max_right 4 U).trans hX)))
  have hlog : 256 ≤ L := by linarith only [hbig,hD₆₄]
  have hl : 0 < L := by linarith
  have hTaylor := Real.pow_div_factorial_le_exp (L/2) (by positivity) 3
  rw [Real.exp_half,Real.exp_log hx] at hTaylor
  norm_num at hTaylor
  have hDL : D*L^2 ≤ Real.sqrt X := by
    nlinarith only [mul_le_mul_of_nonneg_right hbig (sq_nonneg L),hTaylor]
  have htop : W ≤ X := calc
    _ = (D*L^2)*Real.sqrt X := by dsimp [W]; ring
    _ ≤ Real.sqrt X*Real.sqrt X := mul_le_mul_of_nonneg_right hDL (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hx.le
  have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ)<2)
    (show (2 : ℝ) ≤ X by exact_mod_cast (by omega : 2 ≤ X))
  have hlog₂ : Real.log (2*(X : ℝ))^2 ≤ 4*L^2 := by
    rw [Real.log_mul (by norm_num) hx.ne']
    calc
      _ ≤ (2*L)^2 := pow_le_pow_left₀ (add_nonneg (by positivity) hl.le)
        (by dsimp [L]; linarith only [hlog2]) 2
      _ = _ := by ring
  have hw : C*Real.sqrt X*Real.log (2*(X : ℝ))^2 ≤ W := calc
    _ ≤ C*Real.sqrt X*(4*L^2) := mul_le_mul_of_nonneg_left hlog₂ (by positivity)
    _ = 4*C*Real.sqrt X*L^2 := by ring
    _ ≤ W := by dsimp [W,D]; gcongr; exact le_max_right ..
  have hr : Real.sqrt X ≤ W/(64*L^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hp := mul_le_mul_of_nonneg_right hD₆₄ (mul_nonneg (Real.sqrt_nonneg (X : ℝ)) (sq_nonneg L))
    dsimp only [W]
    linarith only [hp]
  apply (h X W h4 hlog htop hw).trans
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro Y hY
  obtain ⟨hs,hk⟩ := mem_filter.mp hY
  exact mem_filter.mpr ⟨hs,hr.trans hk⟩

end GoldbachBridge.RoughReflection
