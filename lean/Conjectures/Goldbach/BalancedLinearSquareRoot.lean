import Mathlib
import Conjectures.Goldbach.PolynomialFourierTransference
import Conjectures.Goldbach.FareyInitialSieveLower
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio
import Conjectures.TwinPrimes.CofactorTwoLinearSieve
import Conjectures.Goldbach.DynThinWindowExceptions
import Conjectures.Goldbach.FrontierVaughanType1Elimination
import Conjectures.Goldbach.FiniteLargeSieve
import Conjectures.Goldbach.ShortProgressionsMeanTheta

/-!
A Fourier comparison on overlapping square-root windows converts almost-all
linear-phase estimates into balanced prime representations. A lower sieve on
the line of representations gives a positive main term. Short arithmetic
progressions handle the major arcs. For the minor arcs, bounded bilinear
blocks force a common logarithmic phase, and two long smooth factors give
quadratic sums along primitive tangent directions.

The dilation argument follows Matomäki, Radziwiłł, Shao, Tao and Teräväinen,
Higher uniformity of arithmetic functions in short intervals II, at
https://doi.org/10.1007/s00222-026-01408-6 . The tangent-line decomposition
adapts Section 8 of Part I by Matomäki, Shao, Tao and Teräväinen at
https://doi.org/10.1017/fmp.2023.28 . The character and Dirichlet polynomial
estimates use the verified ShortProgressionsMeanTheta module, and the
finite spectral bounds use FiniteLargeSieve.
-/

namespace GoldbachBalancedLinear

open Finset
open scoped Classical

def represented (n a b : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a * p + b * q = n ∧
    |((a * p : ℕ) : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt n ∧
    |((b * q : ℕ) : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt n

def missed (n a b : ℕ) : Prop :=
  n.Coprime (a * b) ∧ n % 2 = (a + b) % 2 ∧ ¬ represented n a b

noncomputable def coefficients (N c : ℕ) : Finset ℕ :=
  Icc 1 ⌊(Real.log (N : ℝ)) ^ c⌋₊

noncomputable def badFor (N a b : ℕ) : Finset ℕ :=
  (Icc N (2 * N)).filter fun n => missed n a b

noncomputable def combined (N c : ℕ) : Finset ℕ :=
  (Icc N (2 * N)).filter fun n =>
    ∃ a ∈ coefficients N c, ∃ b ∈ coefficients N c, a.Coprime b ∧ missed n a b

theorem combined_card_le {N c : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ a ∈ coefficients N c, ∀ b ∈ coefficients N c, a.Coprime b →
      ((badFor N a b).card : ℝ) ≤ K) :
    ((combined N c).card : ℝ) ≤ ((coefficients N c).card : ℝ) ^ 2 * K := by
  let I := coefficients N c
  let J := (I ×ˢ I).filter (fun ab => ab.1.Coprime ab.2)
  have sub : combined N c ⊆ J.biUnion (fun ab => badFor N ab.1 ab.2) := by
    intro n hn
    obtain ⟨hnI, a, ha, b, hb, hab, hm⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩,
      mem_filter.mpr ⟨hnI, hm⟩⟩
  have hnat := (card_le_card sub).trans card_biUnion_le
  have hj : J.card ≤ I.card ^ 2 := by
    simpa [sq] using card_le_card (filter_subset (fun ab : ℕ × ℕ => ab.1.Coprime ab.2) (I ×ˢ I))
  calc
    ((combined N c).card : ℝ) ≤ ∑ ab ∈ J, ((badFor N ab.1 ab.2).card : ℝ) := by
      exact_mod_cast hnat
    _ ≤ ∑ _ab ∈ J, K := by
      apply sum_le_sum
      intro ab hab
      obtain ⟨hp, hc⟩ := mem_filter.mp hab
      obtain ⟨ha, hb⟩ := mem_product.mp hp
      exact h _ ha _ hb hc
    _ = (J.card : ℝ) * K := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hK

def UniformPairBound : Prop :=
  ∀ c k : ℕ, ∃ D : ℝ, 0 < D ∧ ∃ T : ℕ, ∀ N : ℕ, T ≤ N → 2 ≤ N →
    ∀ a ∈ coefficients N c, ∀ b ∈ coefficients N c, a.Coprime b →
      ((badFor N a b).card : ℝ) ≤ D * N / (Real.log N) ^ k

theorem combined_bound (h : UniformPairBound) (c E : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ N : ℕ, T ≤ N → 2 ≤ N →
      ((combined N c).card : ℝ) ≤ C * N / (Real.log N) ^ E := by
  obtain ⟨C, hC, T, hpair⟩ := h c (E + 2 * c)
  refine ⟨C,hC,T,?_⟩
  intro N hT hN
  have hlog := Real.log_pos (by exact_mod_cast (by omega : 1 < N) : (1 : ℝ) < N)
  have hcount : ((coefficients N c).card : ℝ) ≤ (Real.log N) ^ c := by
    simpa [coefficients, Nat.card_Icc] using (Nat.floor_le (pow_nonneg hlog.le c))
  have hc2 : ((coefficients N c).card : ℝ) ^ 2 ≤ (Real.log N) ^ (2 * c) := by
    calc
      _ ≤ ((Real.log N) ^ c) ^ 2 := pow_le_pow_left₀ (by positivity) hcount 2
      _ = _ := by rw [← pow_mul, Nat.mul_comm c 2]
  calc
    _ ≤ ((coefficients N c).card : ℝ) ^ 2 * (C * N / (Real.log N) ^ (E + 2*c)) :=
      combined_card_le (by positivity) (hpair N hT hN)
    _ ≤ (Real.log N) ^ (2*c) * (C * N / (Real.log N) ^ (E + 2*c)) :=
      mul_le_mul_of_nonneg_right hc2 (by positivity)
    _ = _ := by rw [pow_add]; field_simp

noncomputable def localFailures (N a b s h : ℕ) : Finset ℕ :=
  (badFor N a b).filter fun n => n ∈ Icc (2*s+2*h) (2*s+6*h)

/-- Each dyadic target is interior to at least h of the scaled summand windows. -/
theorem slide_windows {N a b h : ℕ} (hroom : 8*h + 4 ≤ N) :
    h * (badFor N a b).card ≤
      ∑ s ∈ Icc (N/4) N, (localFailures N a b s h).card := by
  classical
  let I := Icc (N/4) N
  let B := badFor N a b
  have hmult (n : ℕ) (hn : n ∈ B) :
      h ≤ (I.filter (fun s => n ∈ Icc (2*s+2*h) (2*s+6*h))).card := by
    have hnN := mem_Icc.mp (mem_filter.mp hn).1
    by_cases hpos : 0 < h
    · let starts := Icc (n/2-2*h) (n/2-h)
      have hsub : starts ⊆ I.filter (fun s => n ∈ Icc (2*s+2*h) (2*s+6*h)) := by
        intro s hs
        obtain ⟨hl,hu⟩ := mem_Icc.mp hs
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩
      apply le_trans _ (card_le_card hsub)
      simp only [starts, Nat.card_Icc]
      omega
    · omega
  calc
    h * B.card = ∑ _n ∈ B, h := by simp [Nat.mul_comm]
    _ ≤ ∑ n ∈ B, (I.filter (fun s => n ∈ Icc (2*s+2*h) (2*s+6*h))).card :=
      sum_le_sum hmult
    _ = ∑ s ∈ I, (localFailures N a b s h).card := by
      simp only [localFailures, Finset.card_filter]
      exact sum_comm

theorem represented_of_block {n a b p q r H : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hsum : a*p + b*q = n) (hu : a*p ∈ Icc r (r+H)) (hv : b*q ∈ Icc r (r+H))
    (hwidth : (H : ℝ) ≤ 2 * Real.sqrt n) : represented n a b := by
  obtain ⟨hu₁, hu₂⟩ := mem_Icc.mp hu
  obtain ⟨hv₁, hv₂⟩ := mem_Icc.mp hv
  have hdiff : (a*p : ℝ) ≤ (b*q : ℝ) + H := by exact_mod_cast (by omega : a*p ≤ b*q + H)
  have hdiff' : (b*q : ℝ) ≤ (a*p : ℝ) + H := by exact_mod_cast (by omega : b*q ≤ a*p + H)
  have hs : (a*p : ℝ) + (b*q : ℝ) = n := by exact_mod_cast hsum
  refine ⟨p,q,hp,hq,hsum,?_,?_⟩ <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

section Fourier

open PolynomialTransfer
variable {M : ℕ} [NeZero M]

private theorem conv_swap (f g : ZMod M → ℝ) (n : ZMod M) : conv f g n = conv g f n := by
  unfold conv E
  congr 1
  refine Fintype.sum_equiv ((Equiv.neg (ZMod M)).trans (Equiv.addLeft n)) _ _ ?_
  intro x
  change f x * g (n - x) = g (n + -x) * f (n - (n + -x))
  rw [show n - (n + -x) = x by abel, ← sub_eq_add_neg, mul_comm]

private theorem conv_error_one (f u g : ZMod M → ℝ) {δ : ℝ}
    (hF : ∀ r, ‖F f r - F u r‖ ≤ δ) :
    E (fun n => (conv f g n - conv u g n)^2) ≤ δ^2 * E (fun x => g x ^ 2) := by
  let d := fun x => f x - u x
  let g' := fun x => g (-x)
  have hdiff (x : ZMod M) : conv f g x - conv u g x = corr d g' x := by
    simp only [conv, corr, d, g', neg_sub, sub_mul, Esub]
  have henergy : E (fun n => (conv f g n - conv u g n)^2) =
      ∑ r, ‖coeff d g' r‖ ^ 2 := by
    rw [← parseP]
    apply congrArg E
    funext n
    rw [hdiff, CorrP, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hflip : E (fun x => g' x ^ 2) = E (fun x => g x ^ 2) := by
    unfold E
    congr 1
    exact Equiv.sum_comp (Equiv.neg (ZMod M)) (fun x => g x ^ 2)
  calc
    _ = ∑ r, ‖coeff d g' r‖ ^ 2 := henergy
    _ ≤ ∑ r, δ^2 * ‖F g' r‖^2 := by
      apply sum_le_sum
      intro r _
      simp only [coeff, norm_mul, Complex.norm_conj, mul_pow, d, Fsub]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF r) 2) (sq_nonneg _)
    _ = _ := by rw [← mul_sum, parseF, hflip]

/-- The mean square error of a binary convolution from two linear Fourier errors. -/
theorem convolution_comparison (f g u v : ZMod M → ℝ) {δ₁ δ₂ : ℝ}
    (hF : ∀ r, ‖F f r - F u r‖ ≤ δ₁) (hG : ∀ r, ‖F g r - F v r‖ ≤ δ₂) :
    E (fun n => (conv f g n - conv u v n)^2) ≤
      2 * (δ₁^2 * E (fun x => g x ^ 2) + δ₂^2 * E (fun x => u x ^ 2)) := by
  have h₂ : E (fun n => (conv u g n - conv u v n)^2) ≤ δ₂^2 * E (fun x => u x ^ 2) := by
    simpa only [conv_swap u g, conv_swap u v] using conv_error_one g v u hG
  calc
    _ ≤ E (fun n => 2 * ((conv f g n - conv u g n)^2 + (conv u g n - conv u v n)^2)) :=
      Emono fun n => by nlinarith [sq_nonneg ((conv f g n - conv u g n) - (conv u g n - conv u v n))]
    _ = 2 * (E (fun n => (conv f g n - conv u g n)^2) +
             E (fun n => (conv u g n - conv u v n)^2)) := by rw [Emul, Eadd]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (conv_error_one f u g hF) h₂) (by norm_num)

theorem zero_count (S : Finset (ZMod M)) (f g u v : ZMod M → ℝ)
    {t δ₁ δ₂ : ℝ} (ht : 0 ≤ t)
    (hzero : ∀ n ∈ S, conv f g n = 0) (hmain : ∀ n ∈ S, t ≤ conv u v n)
    (hF : ∀ r, ‖F f r - F u r‖ ≤ δ₁) (hG : ∀ r, ‖F g r - F v r‖ ≤ δ₂) :
    (S.card : ℝ) * t^2 ≤ (M : ℝ) *
      (2 * (δ₁^2 * E (fun x => g x ^ 2) + δ₂^2 * E (fun x => u x ^ 2))) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hE := convolution_comparison f g u v hF hG
  rw [E, div_le_iff₀ hM] at hE
  calc
    (S.card : ℝ) * t^2 = ∑ _n ∈ S, t^2 := by simp
    _ ≤ ∑ n ∈ S, (conv f g n - conv u v n)^2 := by
      apply sum_le_sum
      intro n hn
      simpa only [hzero n hn, zero_sub, neg_sq] using
        (pow_le_pow_left₀ ht (hmain n hn) 2)
    _ ≤ ∑ n, (conv f g n - conv u v n)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun n _ _ => sq_nonneg _)
    _ ≤ _ := by simpa only [mul_comm (M : ℝ)] using hE

end Fourier

section Blocks

open PolynomialTransfer
variable {M : ℕ} [NeZero M]

noncomputable def blockWeight (a s H : ℕ) (w : ℕ → ℝ) (x : ZMod M) : ℝ :=
  if x.val ≤ H ∧ a ∣ s + x.val then w ((s + x.val) / a) else 0

noncomputable def primeWeight (k : ℕ) : ℝ := if k.Prime then Real.log k else 0

omit [NeZero M] in
private theorem extract_prime {a s H : ℕ} {x : ZMod M}
    (hx : blockWeight a s H primeWeight x ≠ 0) :
    x.val ≤ H ∧ ∃ p : ℕ, p.Prime ∧ a*p = s+x.val := by
  unfold blockWeight at hx
  split at hx
  · rename_i h
    have hp : ((s+x.val)/a).Prime := by
      by_contra hn
      simp [primeWeight, hn] at hx
    exact ⟨h.1,_,hp,Nat.mul_div_cancel' h.2⟩
  · contradiction

/-- A residue solution lifts to an exact natural-number solution inside the summand window. -/
theorem block_conv_zero {a b s H t : ℕ} (hM : 2*H < M) (ht : t ≤ 2*H)
    (hw : (H : ℝ) ≤ 2 * Real.sqrt (2*s+t : ℕ)) (hm : ¬ represented (2*s+t) a b) :
    conv (blockWeight a s H primeWeight) (blockWeight b s H primeWeight) (t : ZMod M) = 0 := by
  unfold conv E
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro x _
  by_contra hnonzero
  let y := (t : ZMod M) - x
  have hx : blockWeight a s H primeWeight x ≠ 0 := left_ne_zero_of_mul hnonzero
  have hy : blockWeight b s H primeWeight y ≠ 0 := right_ne_zero_of_mul hnonzero
  obtain ⟨hix,p,hp,heap⟩ := extract_prime hx
  obtain ⟨hiy,q,hq,hebq⟩ := extract_prime hy
  have hv : x.val + y.val = t := by
    rw [← ZMod.val_add_of_lt (by omega : x.val+y.val < M),
      show x+y = (t : ZMod M) by dsimp [y]; abel, ZMod.val_natCast_of_lt (by omega)]
  apply hm
  exact represented_of_block (r := s) (H := H) hp hq (by omega) (mem_Icc.mpr ⟨by omega,by omega⟩)
    (mem_Icc.mpr ⟨by omega,by omega⟩) hw

def residue (s n : ℕ) : ZMod M := ((n - 2*s : ℕ) : ZMod M)

theorem window_estimate {N a b s h : ℕ} (hM : 8*h < M) (hw : ((4*h : ℕ) : ℝ) ≤ 2 * Real.sqrt N)
    (u v : ZMod M → ℝ) {t δ₁ δ₂ : ℝ} (ht : 0 ≤ t)
    (hmain : ∀ n ∈ localFailures N a b s h, t ≤ conv u v (residue s n))
    (hF : ∀ r, ‖F (blockWeight a s (4*h) primeWeight) r - F u r‖ ≤ δ₁)
    (hG : ∀ r, ‖F (blockWeight b s (4*h) primeWeight) r - F v r‖ ≤ δ₂) :
    ((localFailures N a b s h).card : ℝ) * t^2 ≤
      (M : ℝ) * (2 * (δ₁^2 * E (fun x : ZMod M => blockWeight b s (4*h) primeWeight x ^ 2) +
        δ₂^2 * E (fun x => u x ^ 2))) := by
  let S := localFailures N a b s h
  have hrange (n : ℕ) (hn : n ∈ S) : 2*s+2*h ≤ n ∧ n ≤ 2*s+6*h :=
    mem_Icc.mp (mem_filter.mp hn).2
  have hval (n : ℕ) (hn : n ∈ S) : (residue (M := M) s n).val = n-2*s := by
    have := hrange n hn
    exact ZMod.val_natCast_of_lt (by omega)
  have hinj : Set.InjOn (residue (M := M) s) (↑S : Set ℕ) := by
    intro n hn m hm he
    have heq := congrArg ZMod.val he
    rw [hval n hn, hval m hm] at heq
    have := hrange n hn
    have := hrange m hm
    omega
  let T := S.image (residue (M := M) s)
  have hcard : T.card = S.card := card_image_of_injOn hinj
  have hzero (r : ZMod M) (hr : r ∈ T) :
      conv (blockWeight a s (4*h) primeWeight) (blockWeight b s (4*h) primeWeight) r = 0 := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hr
    obtain ⟨hnI, hass⟩ := mem_filter.mp (mem_filter.mp hn).1
    obtain ⟨hl,hu⟩ := hrange n hn
    have hnN := (mem_Icc.mp hnI).1
    have heq : 2*s + (n-2*s) = n := by omega
    apply block_conv_zero (by omega) (by omega)
    · rw [heq]
      exact hw.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hnN)) (by norm_num))
    · rw [heq]
      exact hass.2.2
  have hfloor (r : ZMod M) (hr : r ∈ T) : t ≤ conv u v r := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hr
    exact hmain n hn
  simpa only [hcard] using zero_count T _ _ u v ht hzero hfloor hF hG

end Blocks

noncomputable def starts (N : ℕ) : Finset ℕ := Icc (N/4) N

theorem localFailures_card (N a b s h : ℕ) : (localFailures N a b s h).card ≤ 4*h + 1 := by
  have sub : localFailures N a b s h ⊆ Icc (2*s+2*h) (2*s+6*h) :=
    fun _ hn => (mem_filter.mp hn).2
  have hc := card_le_card sub
  rw [Nat.card_Icc] at hc
  omega

/-- Exceptional window starts and exceptional targets within the other windows give one bound. -/
theorem aggregate_windows {N a b h : ℕ} (hroom : 8*h+4 ≤ N) (hh : 0 < h)
    (badStarts : Finset ℕ) {e : ℝ} (he : 0 ≤ e)
    (hbad : (badStarts.card : ℝ) ≤ e*N)
    (hgood : ∀ s ∈ starts N, s ∉ badStarts →
      ((localFailures N a b s h).card : ℝ) ≤ e*(9*h)) :
    ((badFor N a b).card : ℝ) ≤ 23*e*N := by
  let I := starts N
  have hlen : I.card ≤ 2*N := by simp only [I,starts,Nat.card_Icc]; omega
  have hlenR : (I.card : ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hlen
  have hsmall : ((I ∩ badStarts).card : ℝ) ≤ e*N :=
    (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans hbad
  have hbig : ((I \ badStarts).card : ℝ) ≤ 2*(N:ℝ) :=
    (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hlenR
  let count := fun s => ((localFailures N a b s h).card : ℝ)
  have ht : ∀ s, count s ≤ 5 * (h:ℝ) := by
    intro s
    dsimp only [count]
    exact_mod_cast (le_trans (localFailures_card N a b s h) (by omega : 4*h+1 ≤ 5*h))
  have hsum : (∑ s ∈ I, count s) ≤ 5*h*(e*N) + e*(9*h)*(2*N) := by
    have splitI : (∑ s ∈ I, count s) =
        (∑ s ∈ I \ badStarts, count s) + ∑ s ∈ I ∩ badStarts, count s := by
      rw [← sum_union (disjoint_sdiff_inter I badStarts), sdiff_union_inter]
    rw [splitI]
    calc
      _ ≤ (∑ _s ∈ I \ badStarts, e*(9*h)) + ∑ _s ∈ I ∩ badStarts, 5*(h:ℝ) := by
        apply add_le_add
        · exact sum_le_sum (fun s hs => hgood s (mem_sdiff.mp hs).1 (mem_sdiff.mp hs).2)
        · exact sum_le_sum (fun s _ => ht s)
      _ = e*(9*h)*((I \ badStarts).card : ℝ) + 5*h*((I ∩ badStarts).card : ℝ) := by
        simp only [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := by
        rw [add_comm]
        exact add_le_add (mul_le_mul_of_nonneg_left hsmall (by positivity))
          (mul_le_mul_of_nonneg_left hbig (by positivity))
  have hslide : (h : ℝ) * (badFor N a b).card ≤ ∑ s ∈ I, count s := by
    dsimp only [I,starts,count]
    exact_mod_cast slide_windows (a := a) (b := b) hroom
  have hfinal : (h : ℝ) * (badFor N a b).card ≤ h * (23*e*N) := by
    calc _ ≤ _ := hslide.trans hsum
         _ = _ := by ring
  exact (le_of_mul_le_mul_left hfinal (by exact_mod_cast hh : (0:ℝ)<h))

def width (N : ℕ) : ℕ := Nat.sqrt N / 4

private theorem close_power_bases {a p q k s H : ℕ} (ha : 0 < a) (hp : 0 < p)
    (hk : 2 ≤ k) (hpq : p ≤ q) (hH : H^2 ≤ 16*s)
    (hl : s ≤ a*p^k) (hu : a*q^k ≤ s+H) : q ≤ p+4 := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  let d := a*p^(j+1)
  have hd : 0 < d := Nat.mul_pos ha (pow_pos hp _)
  have hpD : p ≤ d := by
    calc
      p = p^1 := (pow_one p).symm
      _ ≤ p^(j+1) := Nat.pow_le_pow_right hp (by omega)
      _ ≤ d := by dsimp [d]; exact Nat.le_mul_of_pos_left _ ha
  have heq : a*p^(j+2) = d*p := by dsimp [d]; rw [pow_succ p (j+1)]; ring
  have hs : s ≤ d^2 := hl.trans (heq.le.trans (by simpa [sq] using Nat.mul_le_mul_left d hpD))
  have hle : H ≤ 4*d := by
    have hsq : H^2 ≤ (4*d)^2 := (hH.trans (Nat.mul_le_mul_left 16 hs)).trans_eq (by ring)
    by_contra! hgt
    exact (not_lt_of_ge hsq) (by simpa only [sq] using Nat.mul_self_lt_mul_self hgt)
  have hq : d*q ≤ a*q^(j+2) := by
    dsimp [d]
    rw [pow_succ q (j+1), Nat.mul_assoc]
    exact Nat.mul_le_mul_left a (Nat.mul_le_mul_right q (Nat.pow_le_pow_left hpq _))
  have hprod : d*q ≤ d*(p+4) := by
    calc _ ≤ s+H := hq.trans hu
         _ ≤ d*p+4*d := Nat.add_le_add (hl.trans heq.le) hle
         _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hprod hd

private def powerBases (a s H k : ℕ) : Finset ℕ :=
  (range (s+H+1)).filter fun p => p.Prime ∧ s ≤ a*p^k ∧ a*p^k ≤ s+H

private theorem powerBases_card {a s H k : ℕ} (ha : 0 < a) (hk : 2 ≤ k) (hw : H^2 ≤ 16*s) :
    (powerBases a s H k).card ≤ 5 := by
  let P := powerBases a s H k
  by_cases hP : P.Nonempty
  · let p := P.min' hP
    have hp : p ∈ P := P.min'_mem hP
    obtain ⟨hpprime,hlo,_⟩ := (mem_filter.mp hp).2
    have hsub : P ⊆ Icc p (p+4) := by
      intro q hq
      have hpq : p ≤ q := P.min'_le q hq
      exact mem_Icc.mpr ⟨hpq, close_power_bases ha hpprime.pos hk hpq hw hlo (mem_filter.mp hq).2.2.2⟩
    apply (card_le_card hsub).trans
    rw [Nat.card_Icc]
    omega
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hP)).le.trans (Nat.zero_le _)

section PrimePowers
open PolynomialTransfer
variable {M : ℕ} [NeZero M]

private noncomputable def powerSupport (a s H : ℕ) : Finset (ZMod M) :=
  univ.filter fun x => blockWeight a s H ArithmeticFunction.vonMangoldt x ≠
    blockWeight a s H primeWeight x

theorem powerSupport_card {a s H : ℕ} (ha : 0 < a) (hw : H^2 ≤ 16*s) :
    (powerSupport (M := M) a s H).card ≤ 5*(Nat.log 2 (s+H)+1) := by
  let L := Nat.log 2 (s+H)
  let K := Icc 2 L
  let T (k : ℕ) := (powerBases a s H k).image (fun p => ((a*p^k-s : ℕ) : ZMod M))
  have hsub : powerSupport a s H ⊆ K.biUnion T := by
    intro x hx
    have hd := (mem_filter.mp hx).2
    dsimp only [blockWeight] at hd
    split at hd
    · rename_i hxw
      let m := (s+x.val)/a
      have hm : a*m = s+x.val := Nat.mul_div_cancel' hxw.2
      have hmle : m ≤ s+H := (Nat.le_mul_of_pos_left m ha).trans (hm.le.trans (by omega))
      have hnp : ¬ m.Prime := by
        intro hp
        exact hd ((ArithmeticFunction.vonMangoldt_apply_prime hp).trans (ite_eq_left hp).symm)
      have hneq : ArithmeticFunction.vonMangoldt m ≠ 0 := by
        simpa only [primeWeight, show ¬ ((s+x.val)/a).Prime from hnp, ite_false] using hd
      obtain ⟨k,hkL,hk,p,hpm,heq,hp⟩ := (isPrimePow_nat_iff_bounded_log m).mp
        (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hneq)
      have hk2 : 2 ≤ k := by
        by_contra! hh
        have hk1 : k = 1 := by omega
        exact hnp (by simpa [heq,hk1] using hp)
      have hkp : k ∈ K := mem_Icc.mpr ⟨hk2,hkL.trans (Nat.log_mono_right hmle)⟩
      have hval : a*p^k = s+x.val := heq ▸ hm
      have hpP : p ∈ powerBases a s H k := mem_filter.mpr
        ⟨mem_range.mpr (by omega), hp, by omega, by omega⟩
      exact mem_biUnion.mpr ⟨k,hkp,mem_image.mpr ⟨p,hpP,by rw [hval, Nat.add_sub_cancel_left, ZMod.natCast_zmod_val]⟩⟩
    · contradiction
  calc
    _ ≤ ∑ k ∈ K, (T k).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _k ∈ K, 5 := sum_le_sum fun k hk =>
      card_image_le.trans (powerBases_card ha (mem_Icc.mp hk).1 hw)
    _ ≤ _ := by simp only [sum_const, smul_eq_mul, K, L, Nat.card_Icc]; omega

private theorem prime_le_mangoldt (m : ℕ) : primeWeight m ≤ ArithmeticFunction.vonMangoldt m := by
  by_cases hp : m.Prime
  · simp [primeWeight, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [primeWeight, hp]

omit [NeZero M] in
private theorem block_difference_bounds (a s H : ℕ) (x : ZMod M) :
    0 ≤ blockWeight a s H ArithmeticFunction.vonMangoldt x - blockWeight a s H primeWeight x ∧
    blockWeight a s H ArithmeticFunction.vonMangoldt x - blockWeight a s H primeWeight x ≤
      Real.log (s+H : ℕ) := by
  unfold blockWeight
  split
  · rename_i hx
    let m := (s+x.val)/a
    have hm : m ≤ s+H := (Nat.div_le_self _ _).trans (Nat.add_le_add_left hx.1 s)
    have hprime : 0 ≤ primeWeight m := by
      unfold primeWeight
      split <;> simp [Real.log_natCast_nonneg]
    have hlog : Real.log m ≤ Real.log (s+H : ℕ) := by
      rcases Nat.eq_zero_or_pos m with hm0 | hpos
      · rw [hm0, Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg _
      · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hm)
    exact ⟨sub_nonneg.mpr (prime_le_mangoldt m),
      (sub_le_self _ hprime).trans (ArithmeticFunction.vonMangoldt_le_log.trans hlog)⟩
  · simpa using Real.log_natCast_nonneg (s+H)

/-- Uniform prime-power removal on intervals of square-root length, including dilated supports. -/
theorem prime_power_fourier_error {a s H : ℕ} (ha : 0 < a) (hw : H^2 ≤ 16*s) (r : ZMod M) :
    ‖F (blockWeight a s H primeWeight) r - F (blockWeight a s H ArithmeticFunction.vonMangoldt) r‖ ≤
      (5*(Nat.log 2 (s+H)+1) : ℕ) * Real.log (s+H : ℕ) / M := by
  let d := fun x : ZMod M => blockWeight a s H ArithmeticFunction.vonMangoldt x -
    blockWeight a s H primeWeight x
  let S := powerSupport (M := M) a s H
  have hsum : ∑ x, d x = ∑ x ∈ S, d x := by
    symm
    apply sum_subset (subset_univ S)
    intro x _ hx
    have same : blockWeight a s H ArithmeticFunction.vonMangoldt x = blockWeight a s H primeWeight x := by
      by_contra hn
      exact hx (mem_filter.mpr ⟨mem_univ _, hn⟩)
    exact sub_eq_zero.mpr same
  calc
    _ = ‖F d r‖ := by rw [norm_sub_rev, Fsub]
    _ ≤ E d := boundF d (fun x => (block_difference_bounds a s H x).1) r
    _ ≤ (S.card : ℝ) * Real.log (s+H : ℕ) / M := by
      unfold E
      rw [hsum]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
      calc
        _ ≤ ∑ _x ∈ S, Real.log (s+H : ℕ) := sum_le_sum fun x _ => (block_difference_bounds a s H x).2
        _ = _ := by simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast powerSupport_card (M := M) ha hw)
        (Real.log_natCast_nonneg _)) (Nat.cast_nonneg M)

end PrimePowers

theorem width_geometry {N : ℕ} (hN : 144 ≤ N) :
    0 < width N ∧ 8*width N+4 ≤ N ∧ ((4*width N : ℕ) : ℝ) ≤ 2*Real.sqrt N := by
  have hs := Nat.sqrt_le_sqrt hN
  have h12 : Nat.sqrt 144 = 12 := Nat.sqrt_eq' 12
  rw [h12] at hs
  have hsquare := Nat.sqrt_le N
  have hlinear : 2*Nat.sqrt N + 4 ≤ Nat.sqrt N * Nat.sqrt N := by
    nlinarith [Nat.mul_le_mul_right (Nat.sqrt N) hs]
  have hw : 4*width N ≤ Nat.sqrt N := by unfold width; omega
  refine ⟨by unfold width; omega, by omega, ?_⟩
  have hr : ((4*width N : ℕ) : ℝ) ≤ Real.sqrt N :=
    (Nat.cast_le.mpr hw).trans Real.nat_sqrt_le_real_sqrt
  linarith [Real.sqrt_nonneg (N:ℝ)]

abbrev modulus (h : ℕ) := 8*h+1

noncomputable def primeBlock (a s h : ℕ) : ZMod (modulus h) → ℝ :=
  blockWeight a s (4*h) primeWeight

noncomputable def mangoldtBlock (a s h : ℕ) : ZMod (modulus h) → ℝ :=
  blockWeight a s (4*h) ArithmeticFunction.vonMangoldt

theorem prime_power_on_dyadic_window {N a s : ℕ} (hN : 144 ≤ N) (ha : 0 < a)
    (hs : s ∈ starts N) (r : ZMod (modulus (width N))) :
    ‖PolynomialTransfer.F (primeBlock a s (width N)) r -
      PolynomialTransfer.F (mangoldtBlock a s (width N)) r‖ ≤
        50 * (Real.log N)^2 / Real.sqrt N := by
  let h := width N
  let K := s + 4*h
  obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs
  have hroot : 4*h ≤ Nat.sqrt N := by dsimp [h,width]; omega
  have hsquare : (4*h)^2 ≤ N :=
    (Nat.pow_le_pow_left hroot 2).trans (by simpa [sq] using Nat.sqrt_le N)
  have hNsmall : N ≤ 16*s := by omega
  have hK₁ : 2 ≤ K := by dsimp [K]; omega
  have hK₂ : K ≤ 2*N := by
    have := Nat.sqrt_le_self N
    dsimp [K]
    omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN : 1 ≤ Real.log N := by
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3,Real.log_three_gt_d9]
  have hlogK : Real.log K ≤ 2 * Real.log N := by
    have hpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have h₁ := Real.log_le_log hpos (by exact_mod_cast hK₂ : (K : ℝ) ≤ 2 * N)
    rw [Real.log_mul (by norm_num) (by linarith : (N : ℝ) ≠ 0)] at h₁
    have h₂ := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast (by omega : 2 ≤ N) : (2 : ℝ) ≤ N)
    linarith
  have hlog2 : (1 : ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnat : (Nat.log 2 K : ℝ) ≤ 4 * Real.log N := by
    rw [← Real.natFloor_logb_natCast 2 K]
    have hb : 0 ≤ Real.logb 2 K :=
      div_nonneg (Real.log_natCast_nonneg _) (by linarith)
    apply (Nat.floor_le hb).trans
    rw [Real.logb, div_le_iff₀ (by linarith : 0 < Real.log 2)]
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (show (0:ℝ) ≤ 4*Real.log N by linarith)]
  have hnum : ((5*(Nat.log 2 K+1) : ℕ) : ℝ) * Real.log K ≤ 50*(Real.log N)^2 := by
    push_cast
    have hfactor : 5*((Nat.log 2 K : ℝ)+1) ≤ 25*Real.log N := by linarith
    calc _ ≤ (25*Real.log N)*(2*Real.log N) :=
           mul_le_mul hfactor hlogK (Real.log_natCast_nonneg _) (by linarith)
         _ = _ := by ring
  have hM : Real.sqrt N ≤ (modulus h : ℝ) := by
    have h12 : 12 ≤ Nat.sqrt N := by
      simpa only [show Nat.sqrt 144 = 12 from Nat.sqrt_eq' 12] using Nat.sqrt_le_sqrt hN
    have hn : Nat.sqrt N + 1 ≤ modulus h := by unfold modulus h width; omega
    exact (Real.real_sqrt_lt_nat_sqrt_succ (a := N)).le.trans (by exact_mod_cast hn)
  exact (prime_power_fourier_error ha (hsquare.trans hNsmall) r).trans
    (div_le_div₀ (by positivity) hnum (Real.sqrt_pos.mpr (by linarith)) hM)

/-- The prime-power contribution is smaller than each fixed inverse power of log N. -/
theorem prime_power_log_saving (k : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ a : ℕ, 0 < a → ∀ s ∈ starts N, ∀ r : ZMod (modulus (width N)),
      ‖PolynomialTransfer.F (primeBlock a s (width N)) r -
        PolynomialTransfer.F (mangoldtBlock a s (width N)) r‖ ≤ 1 / (Real.log N)^k := by
  have h := (isLittleO_log_rpow_rpow_atTop (↑(k+2 : ℕ) : ℝ)
    (by norm_num : (0 : ℝ) < 1/2)).bound (by norm_num : (0 : ℝ) < 1/50)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h,
    Filter.eventually_ge_atTop (144 : ℕ)] with N hsmall hN
  intro a ha s hs r
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hpow : (Real.log N)^(k+2) ≤ (1/50 : ℝ)*Real.sqrt N := by
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hlog.le _), abs_of_nonneg (Real.sqrt_nonneg _)] using hsmall
  apply (prime_power_on_dyadic_window hN ha hs r).trans
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hpos) (pow_pos hlog k)).mpr
  rw [pow_add] at hpow
  nlinarith

/-- A lower bound for the model and precision of the two Fourier approximations on one window. -/
def windowComparison (N a b s h : ℕ) (e : ℝ) : Prop :=
  ∃ u v : ZMod (modulus h) → ℝ, ∃ t δ η : ℝ, 0 < t ∧
    (∀ n ∈ Icc N (2*N), n ∈ Icc (2*s+2*h) (2*s+6*h) →
      n.Coprime (a*b) → n % 2 = (a+b) % 2 →
      t ≤ PolynomialTransfer.conv u v (residue s n)) ∧
    (∀ r, ‖PolynomialTransfer.F (primeBlock a s h) r - PolynomialTransfer.F u r‖ ≤ δ) ∧
    (∀ r, ‖PolynomialTransfer.F (primeBlock b s h) r - PolynomialTransfer.F v r‖ ≤ η) ∧
    2 * (δ^2 * PolynomialTransfer.E (fun x => primeBlock b s h x ^ 2) +
         η^2 * PolynomialTransfer.E (fun x => u x ^ 2)) ≤ e*t^2

theorem few_local_of_comparison {N a b s h : ℕ} {e : ℝ} (he : 0 ≤ e) (hh : 0 < h)
    (hw : ((4*h : ℕ) : ℝ) ≤ 2 * Real.sqrt N) (hcomp : windowComparison N a b s h e) :
    ((localFailures N a b s h).card : ℝ) ≤ e*(9*h) := by
  obtain ⟨u,v,t,δ,η,ht,hmodel,hF,hG,hcost⟩ := hcomp
  have hmain (n : ℕ) (hn : n ∈ localFailures N a b s h) :
      t ≤ PolynomialTransfer.conv u v (residue s n) := by
    obtain ⟨hb,hloc⟩ := mem_filter.mp hn
    obtain ⟨hnI,hm⟩ := mem_filter.mp hb
    exact hmodel n hnI hloc hm.1 hm.2.1
  have hbudget := window_estimate (M := modulus h) (Nat.lt_succ_self _) hw u v ht.le hmain hF hG
  have hcard : ((localFailures N a b s h).card : ℝ) ≤ (modulus h : ℝ) * e := by
    apply le_of_mul_le_mul_right ?_ (sq_pos_of_pos ht)
    calc _ ≤ _ := hbudget
         _ ≤ (modulus h : ℝ) * (e*t^2) := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)
         _ = _ := by ring
  have hsize : (modulus h : ℝ) ≤ 9 * (h : ℝ) := by
    exact_mod_cast (by unfold modulus; omega : modulus h ≤ 9*h)
  simpa only [mul_comm e] using hcard.trans (mul_le_mul_of_nonneg_right hsize he)

def DyadicComparisons : Prop :=
  ∀ c k : ℕ, ∃ D : ℝ, 0 < D ∧ ∃ T : ℕ, ∀ N : ℕ, T ≤ N → 2 ≤ N →
    ∀ a ∈ coefficients N c, ∀ b ∈ coefficients N c, a.Coprime b →
      ∃ badStarts : Finset ℕ, (badStarts.card : ℝ) ≤ D*N / (Real.log N)^k ∧
        ∀ s ∈ starts N, s ∉ badStarts → windowComparison N a b s (width N) (D/(Real.log N)^k)

theorem uniform_pairs_of_comparisons (h : DyadicComparisons) : UniformPairBound := by
  intro c k
  obtain ⟨D,hD,T,hs⟩ := h c k
  refine ⟨23*D,by positivity,max T 144,?_⟩
  intro N hT hN a ha b hb hab
  obtain ⟨B,hB,hgood⟩ := hs N (le_of_max_le_left hT) hN a ha b hb hab
  obtain ⟨hw,hroom,hsize⟩ := width_geometry (le_of_max_le_right hT)
  let e := D/(Real.log N)^k
  have he : 0 ≤ e := div_nonneg hD.le (pow_nonneg (Real.log_natCast_nonneg N) k)
  have hc : (B.card : ℝ) ≤ e*N := by
    calc _ ≤ _ := hB
         _ = _ := by dsimp [e]; ring
  have hfinal := aggregate_windows (a := a) (b := b) hroom hw B he hc
    (fun s hs hn => few_local_of_comparison he hw hsize (hgood s hs hn))
  calc _ ≤ _ := hfinal
       _ = _ := by dsimp [e]; ring

structure AffinePair where
  a : ℕ
  b : ℕ
  p₀ : ℕ
  q₀ : ℕ

namespace AffinePair

def target (L : AffinePair) : ℕ := L.a*L.p₀ + L.b*L.q₀

/-- The product of the two coordinates along the line of representations. -/
def value {R : Type*} [CommRing R] (L : AffinePair) (t : R) : R :=
  (L.p₀ + L.b*t) * (L.q₀ - L.a*t)

def roots (L : AffinePair) (d : ℕ) : Finset (ZMod d) :=
  match d with
  | 0 => ∅
  | d+1 => univ.filter fun t : ZMod (d+1) => L.value t = 0

theorem mem_roots (L : AffinePair) (d : ℕ) [NeZero d] (t : ZMod d) :
    t ∈ L.roots d ↔ L.value t = 0 := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d => simp [roots]

private theorem common_prime_impossible {a b p : ℕ} (hp : p.Prime) (hc : a.Coprime b)
    (ha : p ∣ a) (hb : p ∣ b) : False :=
  hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd ha hb)

private theorem linear_root_bound {p : ℕ} [Fact p.Prime] (u v : ZMod p) (h : v = 0 → u ≠ 0) :
    (univ.filter (fun t : ZMod p => u+v*t=0)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  by_cases hv : v = 0
  · exact ((h hv) (by simpa [hv] using hi')).elim
  · exact mul_left_cancel₀ hv (add_left_cancel (hi'.trans hj'.symm))

theorem roots_at_prime (L : AffinePair) {p : ℕ} (hp : p.Prime)
    (hc : L.target.Coprime (L.a*L.b)) : (L.roots p).card ≤ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  let F₁ := univ.filter (fun t : ZMod p => (L.p₀ : ZMod p) + L.b*t = 0)
  let F₂ := univ.filter (fun t : ZMod p => (L.q₀ : ZMod p) + (-(L.a : ZMod p))*t = 0)
  have hn : (L.target : ZMod p) = (L.a : ZMod p)*L.p₀ + (L.b : ZMod p)*L.q₀ := by
    simp [target]
  have h₁ : F₁.card ≤ 1 := by
    apply linear_root_bound
    intro hb hx
    have hnp : (L.target : ZMod p) = 0 := by rw [hn,hb,hx]; ring
    exact common_prime_impossible hp hc ((ZMod.natCast_eq_zero_iff ..).mp hnp)
      (dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff ..).mp hb) _)
  have h₂ : F₂.card ≤ 1 := by
    apply linear_root_bound
    intro ha hy
    have ha' : (L.a : ZMod p) = 0 := neg_eq_zero.mp ha
    have hnp : (L.target : ZMod p) = 0 := by rw [hn,ha',hy]; ring
    exact common_prime_impossible hp hc ((ZMod.natCast_eq_zero_iff ..).mp hnp)
      (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff ..).mp ha') _)
  have sub : L.roots p ⊆ F₁ ∪ F₂ := by
    intro z hz
    rcases mul_eq_zero.mp ((L.mem_roots p z).mp hz) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by simpa [sub_eq_add_neg] using h⟩)
  have := (card_le_card sub).trans (card_union_le F₁ F₂)
  omega

private theorem parity_witness : ∀ a b x y : ZMod 2, (a ≠ 0 ∨ b ≠ 0) →
    a*x+b*y = a+b → ∃ k : ZMod 2, (x+b*k)*(y-a*k) ≠ 0 := by decide

theorem roots_at_two (L : AffinePair) (hab : L.a.Coprime L.b)
    (hpar : L.target % 2 = (L.a+L.b) % 2) : (L.roots 2).card ≤ 1 := by
  have hab' : (L.a : ZMod 2) ≠ 0 ∨ (L.b : ZMod 2) ≠ 0 := by
    by_cases ha : (L.a : ZMod 2) = 0
    · right
      intro hb
      exact common_prime_impossible Nat.prime_two hab
        ((ZMod.natCast_eq_zero_iff ..).mp ha) ((ZMod.natCast_eq_zero_iff ..).mp hb)
    · exact Or.inl ha
  have ht : (L.target : ZMod 2) = ((L.a+L.b : ℕ) : ZMod 2) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr hpar
  obtain ⟨k,hk⟩ := parity_witness L.a L.b L.p₀ L.q₀ hab' (by simpa [target] using ht)
  have sub : L.roots 2 ⊆ univ.erase k := by
    intro j hj
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rintro rfl
    exact hk ((L.mem_roots 2 j).mp hj)
  exact (card_le_card sub).trans (by simp [ZMod.card])

theorem card_roots_mul (L : AffinePair) {q r : ℕ} [NeZero q] [NeZero r] (hc : q.Coprime r) :
    (L.roots (q*r)).card = (L.roots q).card * (L.roots r).card := by
  let e := ZMod.chineseRemainder hc
  have hmem (z : ZMod (q*r)) : e z ∈ L.roots q ×ˢ L.roots r ↔ z ∈ L.roots (q*r) := by
    have heval : e (L.value z) = (L.value (e z).1, L.value (e z).2) := by
      simp only [value,map_natCast,map_add,map_sub,map_mul]
      rfl
    simp only [mem_product, mem_roots]
    constructor
    · rintro ⟨hq,hr⟩
      apply e.injective
      rw [heval, map_zero]
      exact Prod.ext hq hr
    · intro hz
      rw [hz, map_zero] at heval
      exact ⟨(congrArg Prod.fst heval).symm, (congrArg Prod.snd heval).symm⟩
  rw [← card_product]
  apply card_bij' (fun z _ => e z) (fun y _ => e.symm y)
  · exact fun z hz => (hmem z).mpr hz
  · intro y hy
    exact (hmem (e.symm y)).mp (by rwa [RingEquiv.apply_symm_apply])
  · exact fun _ _ => e.symm_apply_apply _
  · exact fun _ _ => e.apply_symm_apply _

theorem card_roots_prod (L : AffinePair) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (L.roots (∏ p ∈ P, p)).card = ∏ p ∈ P, (L.roots p).card := by
  induction P using Finset.induction_on with
  | empty =>
    have hroot : L.roots 1 = univ := by
      ext t
      simp only [mem_roots,mem_univ,iff_true]
      exact Subsingleton.elim _ _
    simp [hroot]
  | @insert p P hnot ih =>
    have hprime := hp p (mem_insert_self ..)
    have hP : ∀ q ∈ P, q.Prime := fun q hq => hp _ (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ P, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hprime (hP _ hq)).mpr (by rintro rfl; exact hnot hq)
    let : NeZero p := ⟨hprime.ne_zero⟩
    let : NeZero (∏ q ∈ P, q) := ⟨(prod_pos (fun q hq => (hP _ hq).pos)).ne'⟩
    rw [prod_insert hnot,prod_insert hnot,L.card_roots_mul hc,ih hP]

def hit (L : AffinePair) (d j : ℕ) : Prop := d ∣ (L.value (j : ℤ)).natAbs

noncomputable def density (L : AffinePair) (d : ℕ) : ℝ := ((L.roots d).card : ℝ) / d

theorem hit_iff (L : AffinePair) {d : ℕ} [NeZero d] (j : ℕ) :
    L.hit d j ↔ (j : ZMod d) ∈ L.roots d := by
  rw [hit, ← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, mem_roots]
  simp [value]

theorem hits_iff (L : AffinePair) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (j : ℕ) :
    (∀ p ∈ P, L.hit p j) ↔ L.hit (∏ p ∈ P, p) j := by
  constructor
  · exact Finset.prod_primes_dvd _ (fun p hp => (hP p hp).prime)
  · intro hd p hp
    exact dvd_trans (dvd_prod_of_mem (fun x : ℕ => x) hp) hd

open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley

theorem intersection_error (L : AffinePair) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (start len : ℕ) :
    |intersectionCount (Ico start (start+len)) L.hit P -
        (len : ℝ) * ∏ p ∈ P, L.density p| ≤ ∏ p ∈ P, ((L.roots p).card : ℝ) := by
  let d := ∏ p ∈ P, p
  have hd : 0 < d := prod_pos fun p hp => (hP p hp).pos
  let : NeZero d := ⟨hd.ne'⟩
  let I := Ico start (start+len)
  have heq : I.filter (fun j : ℕ => ∀ p ∈ P, L.hit p j) =
      I.filter (fun j : ℕ => (j : ZMod d) ∈ L.roots d) := by
    apply filter_congr
    exact fun j _ => (L.hits_iff P hP j).trans (L.hit_iff j)
  have h := Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.zmod_predicate_Ico_discrepancy
    d (fun t => t ∈ L.roots d) start len
  have hr : univ.filter (fun t => t ∈ L.roots d) = L.roots d := by ext; simp
  rw [hr] at h
  have hc : (((L.roots d).card : ℕ) : ℝ) = ∏ p ∈ P, ((L.roots p).card : ℝ) := by
    exact_mod_cast L.card_roots_prod P hP
  have hdens : (∏ p ∈ P, L.density p) = ((L.roots d).card : ℝ) / d := by
    simp only [density,prod_div_distrib,hc,d,Nat.cast_prod]
  change |((I.filter _).card : ℝ) - (len : ℝ) * _| ≤ _
  rw [heq,hdens,← hc]
  simpa only [I,mul_div_assoc] using h

noncomputable def survivors (L : AffinePair) (P : Finset ℕ) (start len : ℕ) : Finset ℕ :=
  (Ico start (start+len)).filter (fun j => ∀ p ∈ P, ¬ L.hit p j)

private theorem density_bounds (L : AffinePair) {p : ℕ} (hp : p.Prime) :
    0 ≤ L.density p ∧ L.density p ≤ 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hc : (L.roots p).card ≤ p := by simpa [ZMod.card] using card_le_card (subset_univ (L.roots p))
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast hp.pos : 0 < (p:ℝ))).mpr (by exact_mod_cast hc)⟩

private theorem subsets_modulus_bound {P S : Finset ℕ} {z m : ℕ} (hz : 1 ≤ z)
    (hmax : ∀ p ∈ P, p ≤ z) (hS : S ∈ smallSubsets P m) : (∏ p ∈ S, p) ≤ z^m := by
  obtain ⟨hsub,hcard⟩ := mem_filter.mp hS
  have hs := mem_powerset.mp hsub
  calc
    _ ≤ ∏ _p ∈ S, z := prod_le_prod (fun p hp => hmax p (hs hp))
    _ = z^S.card := by simp
    _ ≤ z^m := Nat.pow_le_pow_right hz hcard

private theorem smallSubsets_card_bound {P : Finset ℕ} {z m : ℕ} (hz : 1 ≤ z)
    (hP : ∀ p ∈ P, p.Prime) (hmax : ∀ p ∈ P, p ≤ z) :
    (smallSubsets P m).card ≤ z^m := by
  let f := fun S : Finset ℕ => ∏ p ∈ S, p
  have hpr (S : Finset ℕ) (hS : S ∈ smallSubsets P m) : ∀ p ∈ S, p.Prime :=
    fun p hp => hP p (mem_powerset.mp (mem_filter.mp hS).1 hp)
  have hinj : Set.InjOn f (↑(smallSubsets P m) : Set (Finset ℕ)) := by
    intro S hS T hT h
    have eq := congrArg Nat.primeFactors h
    simpa only [f,Nat.primeFactors_prod (hpr S hS),Nat.primeFactors_prod (hpr T hT)] using eq
  have hsubset : (smallSubsets P m).image f ⊆ Icc 1 (z^m) := by
    intro d hd
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨prod_pos fun p hp => (hpr S hS p hp).pos, subsets_modulus_bound hz hmax hS⟩
  simpa [card_image_of_injOn hinj] using card_le_card hsubset

private theorem indicator_product (P : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
    (∏ p ∈ P, if f p then (1:ℝ) else 0) = if ∀ p ∈ P, f p then 1 else 0 := by
  by_cases hall : ∀ p ∈ P, f p
  · rw [ite_eq_left hall]
    exact prod_eq_one fun p hp => ite_eq_left (hall p hp)
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨p,hp,hnot⟩ := hall
    exact prod_eq_zero hp (ite_eq_right hnot)

private noncomputable def truncatedCount (L : AffinePair) (P : Finset ℕ) (start len m : ℕ) : ℝ :=
  ∑ S ∈ smallSubsets P m, (-1:ℝ)^S.card * intersectionCount (Ico start (start+len)) L.hit S

private theorem truncatedCount_sum (L : AffinePair) (P : Finset ℕ) (start len m : ℕ) :
    L.truncatedCount P start len m = ∑ j ∈ Ico start (start+len),
      truncation P (fun p => if L.hit p j then (1:ℝ) else 0) m := by
  let I := Ico start (start+len)
  let v := fun j p => if L.hit p j then (1:ℝ) else 0
  have hcount (S : Finset ℕ) : (∑ j ∈ I, ∏ p ∈ S, v j p) = intersectionCount I L.hit S := by
    simp only [v, indicator_product, sum_boole, intersectionCount]
  calc
    _ = ∑ S ∈ smallSubsets P m, ∑ j ∈ I, (-1:ℝ)^S.card * ∏ p ∈ S, v j p := by
      apply sum_congr rfl
      intro S _
      rw [← mul_sum, hcount]
    _ = ∑ j ∈ I, ∑ S ∈ smallSubsets P m, (-1:ℝ)^S.card * ∏ p ∈ S, v j p := sum_comm
    _ = _ := sum_congr rfl (fun j _ => (truncation_eq_smallSubsets P (v j) m).symm)

private theorem actual_error_sign (L : AffinePair) (P : Finset ℕ) (start len m : ℕ) :
    0 ≤ (-1:ℝ)^m * (L.truncatedCount P start len m - (L.survivors P start len).card) := by
  let I := Ico start (start+len)
  let v := fun j p => if L.hit p j then (1:ℝ) else 0
  have heq : L.truncatedCount P start len m = ∑ j ∈ I, truncation P (v j) m :=
    L.truncatedCount_sum P start len m
  have hsurv : ((L.survivors P start len).card : ℝ) =
      ∑ j ∈ I, if ∀ p ∈ P, ¬L.hit p j then (1:ℝ) else 0 := by simp [I,survivors]
  rw [heq,hsurv,←sum_sub_distrib,mul_sum]
  apply sum_nonneg
  intro j _
  have hh := (bonferroni P (v j) (fun p _ => by dsimp [v]; split <;> norm_num) m).1
  have hfactor (p : ℕ) : 1-v j p = if ¬L.hit p j then 1 else 0 := by
    dsimp [v]; split <;> simp_all
  simpa only [hfactor, indicator_product] using hh

private theorem truncated_error (L : AffinePair) {P : Finset ℕ} {z : ℕ} (hz : 1 ≤ z)
    (hp : ∀ p ∈ P, p.Prime) (hmax : ∀ p ∈ P, p ≤ z) (start len m : ℕ) :
    |(len:ℝ)*truncation P L.density m - L.truncatedCount P start len m| ≤ ((z:ℝ)^m)^2 := by
  let U := smallSubsets P m
  let I := Ico start (start+len)
  let diff := fun S : Finset ℕ => (len:ℝ)*(∏ p ∈ S, L.density p) - intersectionCount I L.hit S
  let sign := fun S : Finset ℕ => (-1:ℝ)^S.card
  have hdiff (S : Finset ℕ) (hS : S ∈ U) : |sign S * diff S| ≤ (z:ℝ)^m := by
    have hsub := mem_powerset.mp (mem_filter.mp hS).1
    have hpr : ∀ q ∈ S, q.Prime := fun q hq => hp q (hsub hq)
    let d := ∏ q ∈ S, q
    have hd : 0 < d := prod_pos fun q hq => (hpr q hq).pos
    let : NeZero d := ⟨hd.ne'⟩
    have hcard : (L.roots d).card ≤ d := by simpa [ZMod.card] using card_le_card (subset_univ (L.roots d))
    calc
      _ = |diff S| := by simp [sign,abs_mul,abs_pow]
      _ ≤ ∏ q ∈ S, ((L.roots q).card : ℝ) := by
        dsimp only [diff]
        rw [abs_sub_comm]
        exact L.intersection_error S hpr start len
      _ ≤ _ := by
        exact_mod_cast ((L.card_roots_prod S hpr).symm.le.trans
          (hcard.trans (subsets_modulus_bound hz hmax hS)))
  have hsum : (len:ℝ)*truncation P L.density m - L.truncatedCount P start len m =
      ∑ S ∈ U, sign S * diff S := by
    rw [truncatedCount,truncation_eq_smallSubsets,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    dsimp only [sign,diff]
    ring
  rw [hsum]
  calc
    _ ≤ ∑ S ∈ U, |sign S * diff S| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ U, (z:ℝ)^m := sum_le_sum hdiff
    _ = (U.card : ℝ)*(z:ℝ)^m := by simp
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast smallSubsets_card_bound (m:=m) hz hp hmax)
        (by positivity)

private theorem model_truncation_bound (L : AffinePair) {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (m : ℕ) :
    (-1:ℝ)^m * (truncation P L.density m - ∏ p ∈ P, (1-L.density p)) ≤
      (∑ p ∈ P, L.density p)^(m+1)/((m+1).factorial:ℝ) :=
  ((bonferroni P L.density (fun p h => L.density_bounds (hp p h)) m).2).trans
    (elementary_le_sum_pow_div_factorial P L.density
      (fun p h => (L.density_bounds (hp p h)).1) (m+1))

/-- Lower Brun sieve on an arbitrary translated interval for the two affine coordinates. -/
theorem finite_sieve_lower (L : AffinePair) {P : Finset ℕ} {z : ℕ} (hz : 1 ≤ z)
    (hp : ∀ p ∈ P, p.Prime) (hmax : ∀ p ∈ P, p ≤ z) (start len k : ℕ) :
    (len : ℝ) * ((∏ p ∈ P, (1-L.density p)) -
      (∑ p ∈ P, L.density p) ^ (2*k+2) / ((2*k+2).factorial : ℝ)) -
      ((z : ℝ) ^ (2*k+1)) ^ 2 ≤ ((L.survivors P start len).card : ℝ) := by
  let m := 2*k+1
  have ha := L.actual_error_sign P start len m
  have hi := L.model_truncation_bound hp m
  have hsign : (-1:ℝ)^m = -1 := by simp [m,pow_succ,pow_mul]
  rw [hsign] at ha hi
  have hscaled := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg len)
  have hr := (abs_le.mp (L.truncated_error hz hp hmax start len m)).2
  change (len:ℝ)*((∏ p ∈ P, (1-L.density p)) -
    (∑ p ∈ P, L.density p)^(m+1)/((m+1).factorial:ℝ)) - ((z:ℝ)^m)^2 ≤ _
  linarith

theorem finite_sieve_upper (L : AffinePair) {P : Finset ℕ} {z : ℕ} (hz : 1 ≤ z)
    (hp : ∀ p ∈ P, p.Prime) (hmax : ∀ p ∈ P, p ≤ z) (start len k : ℕ) :
    ((L.survivors P start len).card : ℝ) ≤
    (len : ℝ) * ((∏ p ∈ P, (1-L.density p)) +
      (∑ p ∈ P, L.density p) ^ (2*k+1) / ((2*k+1).factorial : ℝ)) +
      ((z : ℝ) ^ (2*k)) ^ 2 := by
  let m := 2*k
  have ha := L.actual_error_sign P start len m
  have hi := L.model_truncation_bound hp m
  have hsign : (-1:ℝ)^m = 1 := by simp [m,pow_mul]
  rw [hsign] at ha hi
  have hscaled := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg len)
  have hr := (abs_le.mp (L.truncated_error hz hp hmax start len m)).1
  change _ ≤ (len:ℝ)*((∏ p ∈ P, (1-L.density p)) +
    (∑ p ∈ P, L.density p)^(m+1)/((m+1).factorial:ℝ)) + ((z:ℝ)^m)^2
  linarith

theorem density_le_two_thirds (L : AffinePair) {p : ℕ} (hp : p.Prime)
    (hn : L.target.Coprime (L.a*L.b)) (hab : L.a.Coprime L.b)
    (hpar : L.target % 2 = (L.a+L.b) % 2) : L.density p ≤ 2/3 := by
  unfold density
  by_cases h₂ : p=2
  · subst p
    have h : (((L.roots 2).card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast L.roots_at_two hab hpar
    push_cast
    linarith
  · have h3 : (3:ℝ) ≤ p := by exact_mod_cast (by have := hp.two_le; omega : 3 ≤ p)
    have hroot : (((L.roots p).card : ℕ) : ℝ) ≤ 2 := by exact_mod_cast L.roots_at_prime hp hn
    apply (div_le_iff₀ (by linarith : (0:ℝ)<p)).mpr
    linarith

theorem density_product_floor (L : AffinePair) {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (hn : L.target.Coprime (L.a*L.b)) (hab : L.a.Coprime L.b)
    (hpar : L.target % 2 = (L.a+L.b) % 2) :
    Real.exp (-3 * ∑ p ∈ P, L.density p) ≤ ∏ p ∈ P, (1-L.density p) := by
  rw [mul_sum,Real.exp_sum]
  apply fareyProdLe (fun _ _ => (Real.exp_pos _).le)
  intro p hmem
  let x := L.density p
  have hx : 0 ≤ x := (L.density_bounds (hp p hmem)).1
  have hu : x ≤ 2/3 := L.density_le_two_thirds (hp p hmem) hn hab hpar
  have hpos : 0 < 1-x := by linarith
  have hi : (1-x)⁻¹ ≤ 3 := by
    rw [inv_eq_one_div,div_le_iff₀ hpos]
    linarith
  apply (Real.le_log_iff_exp_le hpos).mp
  change -3*x ≤ Real.log (1-x)
  calc
    -3*x ≤ -((1-x)⁻¹*x) := by linarith [mul_le_mul_of_nonneg_right hi hx]
    _ = 1 - (1-x)⁻¹ := by field_simp; ring
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos hpos

private theorem factorial_half_power (u : ℕ) : u^u ≤ (2*u).factorial := by
  have h1 : u^u ≤ (u+1)^u := Nat.pow_le_pow_left (Nat.le_succ _) _
  have h2 : (u+1)^u ≤ u.factorial * (u+1)^u := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  simpa only [two_mul] using (h1.trans h2).trans (Nat.factorial_mul_pow_le_factorial (m:=u) (n:=u))

private theorem even_factorial_tail {S : ℝ} (hS : 0 ≤ S) {u : ℕ} (hu : 0 < u)
    (hsq : 4*S^2 ≤ u) : S^(2*u) / ((2*u).factorial : ℝ) ≤ Real.exp (-(u:ℝ)) := by
  have huR : (0:ℝ)<u := by exact_mod_cast hu
  have hf : (u:ℝ)^u ≤ ((2*u).factorial : ℝ) := by exact_mod_cast factorial_half_power u
  have hfour : S^2/(u:ℝ) ≤ 1/4 := by rw [div_le_iff₀ huR]; linarith
  have he1 : (1/4:ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  calc
    _ ≤ S^(2*u)/(u:ℝ)^u := div_le_div_of_nonneg_left (pow_nonneg hS _) (pow_pos huR _) hf
    _ = (S^2/(u:ℝ))^u := by rw [div_pow,←pow_mul]
    _ ≤ (1/4:ℝ)^u := pow_le_pow_left₀ (div_nonneg (sq_nonneg _) huR.le) hfour _
    _ ≤ (Real.exp (-1))^u := pow_le_pow_left₀ (by norm_num) he1 _
    _ = Real.exp (-(u:ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

private theorem odd_factorial_tail {S : ℝ} (hS : 0 ≤ S) {u : ℕ} (hu : 0 < u)
    (hsq : 4*S^2 ≤ u) (hlin : S ≤ 2*u+1) :
    S^(2*u+1)/((2*u+1).factorial:ℝ) ≤ Real.exp (-(u:ℝ)) := by
  have hquot : S/(2*(u:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr hlin
  calc
    _ = (S^(2*u)/((2*u).factorial:ℝ)) * (S/(2*(u:ℝ)+1)) := by
      rw [Nat.factorial_succ,pow_succ]
      push_cast
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ (S^(2*u)/((2*u).factorial:ℝ)) := mul_le_of_le_one_right (by positivity) hquot
    _ ≤ _ := even_factorial_tail hS hu hsq

private theorem factorial_tail {S : ℝ} (hS : 0 ≤ S) {u : ℕ} (hu : 0 < u)
    (hsq : 4*S^2 ≤ u) (hlin : 3*S+1 ≤ u) :
    S^(2*u) / ((2*u).factorial : ℝ) ≤ Real.exp (-3*S)/2 := by
  have he2 : Real.exp (-1) ≤ (1/2:ℝ) := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le
  calc
    _ ≤ Real.exp (-(u:ℝ)) := even_factorial_tail hS hu hsq
    _ ≤ Real.exp (-3*S + -1) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-3*S)*Real.exp (-1) := Real.exp_add ..
    _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left he2 (Real.exp_pos (-3*S)).le

theorem sieve_density_lower (L : AffinePair) {P : Finset ℕ} {z : ℕ} (hz : 1 ≤ z)
    (hp : ∀ p ∈ P, p.Prime) (hmax : ∀ p ∈ P, p ≤ z)
    (hn : L.target.Coprime (L.a*L.b)) (hab : L.a.Coprime L.b)
    (hpar : L.target % 2 = (L.a+L.b) % 2) (start len k : ℕ)
    (hsq : 4*(∑ p ∈ P, L.density p)^2 ≤ (k:ℝ)+1)
    (hlin : 3*(∑ p ∈ P, L.density p)+1 ≤ (k:ℝ)+1) :
    (len : ℝ) * (Real.exp (-3*∑ p ∈ P, L.density p)/2) -
      ((z : ℝ) ^ (2*k+1))^2 ≤ ((L.survivors P start len).card : ℝ) := by
  let S := ∑ p ∈ P, L.density p
  have hS : 0 ≤ S := sum_nonneg fun p h => (L.density_bounds (hp p h)).1
  have ht := factorial_tail (S:=S) hS (u:=k+1) (by omega) (by exact_mod_cast hsq) (by exact_mod_cast hlin)
  rw [show 2*(k+1)=2*k+2 by ring] at ht
  have hprod := L.density_product_floor hp hn hab hpar
  have hfactor : Real.exp (-3*S)/2 ≤ (∏ p ∈ P, (1-L.density p)) -
      S ^ (2*k+2) / ((2*k+2).factorial : ℝ) := by
    change Real.exp (-3*S) ≤ _ at hprod
    linarith
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg len)) _).trans
    (L.finite_sieve_lower hz hp hmax start len k)

open ErdosStraus.PrimeEstimates.Mertens

theorem sum_density_of_roots_le (L : AffinePair) {P : Finset ℕ} {z : ℕ}
    (hroots : ∀ p ∈ P, (L.roots p).card ≤ 2) (hp : ∀ p ∈ P, p.Prime) (hmax : ∀ p ∈ P, p ≤ z) :
    (∑ p ∈ P, L.density p) ≤ 2*primeReciprocalSum z := by
  have hpSub : P ⊆ primesUpTo z := fun p h => mem_primesUpTo.mpr ⟨hp p h,hmax p h⟩
  calc
    _ ≤ ∑ p ∈ P, 2*(1/(p:ℝ)) := by
      apply sum_le_sum
      intro p h
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hroots p h) (by positivity)
    _ ≤ ∑ p ∈ primesUpTo z, 2*(1/(p:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hpSub (fun p _ _ => by positivity)
    _ = _ := (mul_sum ..).symm

theorem sum_density_le (L : AffinePair) {P : Finset ℕ} {z : ℕ}
    (hn : L.target.Coprime (L.a*L.b)) (hp : ∀ p ∈ P, p.Prime) (hmax : ∀ p ∈ P, p ≤ z) :
    (∑ p ∈ P, L.density p) ≤ 2*primeReciprocalSum z :=
  L.sum_density_of_roots_le (fun p h => L.roots_at_prime (hp p h) hn) hp hmax

private theorem reciprocal_bound :
    ∀ᶠ N : ℕ in Filter.atTop, 2 * primeReciprocalSum N ≤ 3 * Real.log (Real.log N) := by
  obtain ⟨C,hC,H⟩ := mertensSecond
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(Real.tendsto_log_atTop.comp hL).eventually_ge_atTop
    (2*(|mertensSecondConstant|+C)), hL.eventually_ge_atTop 1,
    Filter.eventually_ge_atTop (2:ℕ)] with N hloglog hlog hN
  have hh := (abs_le.mp (H (N:ℝ) (by exact_mod_cast hN))).2
  rw [Nat.floor_natCast] at hh
  have hdiv : C/Real.log N ≤ C := div_le_self hC.le hlog
  change 2*(|mertensSecondConstant|+C) ≤ Real.log (Real.log N) at hloglog
  linarith [le_abs_self mertensSecondConstant]

noncomputable def sieveRank (N : ℕ) : ℕ := ⌈50 * (Real.log (Real.log N))^2⌉₊

private theorem rounding_bound :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ z : ℕ, 1 ≤ z →
      Real.log z ≤ (Real.log N)^(1/5:ℝ) →
      ((z : ℝ)^(2*sieveRank N+1))^2 ≤ (N : ℝ)^(1/6:ℝ) := by
  let L := fun N : ℕ => Real.log (N : ℝ)
  have ht : Filter.Tendsto L Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2
    (by norm_num : (0 : ℝ) < 4/5)).bound (by norm_num : (0:ℝ)<1/1236)
  filter_upwards [ht.eventually hsmall, ht.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    Filter.eventually_ge_atTop (2:ℕ)] with N hs hL hll hN
  change 1 ≤ Real.log (L N) at hll
  have hLp : 0 < L N := by linarith
  have hss : (Real.log (L N))^2 ≤ (1/1236 : ℝ) * (L N)^(4/5:ℝ) := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log (L N))),
      abs_of_nonneg (Real.rpow_nonneg hLp.le _)] using hs
  have hk := Nat.ceil_lt_add_one (by positivity : 0 ≤ 50*(Real.log (L N))^2)
  have hk' : 4*(sieveRank N : ℝ)+2 ≤ 206*(Real.log (L N))^2 := by
    change 4*(⌈50*(Real.log (L N))^2⌉₊:ℝ)+2 ≤ _
    nlinarith [sq_nonneg (Real.log (L N)-1)]
  have hbase : 4*(sieveRank N : ℝ)+2 ≤ (L N)^(4/5:ℝ)/6 := by linarith
  intro z hz hzLog
  have hzpos : 0 < (z:ℝ) := by exact_mod_cast (by omega : 0<z)
  have hnpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hjoined : (4*(sieveRank N : ℝ)+2)*Real.log z ≤ L N / 6 := by
    calc
      _ ≤ ((L N)^(4/5:ℝ)/6) * (L N)^(1/5:ℝ) :=
        mul_le_mul hbase hzLog (Real.log_natCast_nonneg _) (by positivity)
      _ = ((L N)^(4/5:ℝ) * (L N)^(1/5:ℝ))/6 := by ring
      _ = L N/6 := by rw [← Real.rpow_add hLp]; norm_num
  apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hnpos _)).mp
  rw [Real.log_pow,Real.log_pow,Real.log_rpow hnpos]
  push_cast
  change _ ≤ (1/6:ℝ)*L N
  linarith

/-- Uniform lower sieve for intervals of length at least N to the one-third. -/
theorem eventual_survivors :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (L : AffinePair) (P : Finset ℕ) (z start len : ℕ),
      L.a.Coprime L.b → L.target.Coprime (L.a*L.b) → L.target % 2 = (L.a+L.b) % 2 →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ z) → 1 ≤ z → z ≤ N →
      Real.log z ≤ (Real.log N)^(1/5:ℝ) → (N:ℝ)^(1/3:ℝ) ≤ len →
      (len:ℝ) / (4*(Real.log N)^9) ≤ ((L.survivors P start len).card : ℝ) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hc := (isLittleO_log_rpow_rpow_atTop (↑(9:ℕ):ℝ)
    (by norm_num : (0:ℝ)<1/6)).bound (by norm_num : (0:ℝ)<1/4)
  filter_upwards [reciprocal_bound,rounding_bound,(Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    ht.eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hc,
    Filter.eventually_ge_atTop (2:ℕ)] with N hrec hround hll hlog hpow hN
  intro L P z start len hab hn hpar hp hmax hz hzN hzLog hlen
  let W := Real.log (N:ℝ)
  let Y := Real.log W
  let S := ∑ p ∈ P, L.density p
  change 1 ≤ Y at hll
  change 1 ≤ W at hlog
  have hW : 0 < W := by linarith
  have hnp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hS : 0 ≤ S := sum_nonneg fun p h => (L.density_bounds (hp p h)).1
  have hSY : S ≤ 3*Y :=
    (L.sum_density_le hn hp (fun p h => (hmax p h).trans hzN)).trans hrec
  have hr : 50*Y^2 ≤ (sieveRank N : ℝ) := Nat.le_ceil _
  have hs2 := pow_le_pow_left₀ hS hSY 2
  have h1 : 4*S^2 ≤ (sieveRank N : ℝ)+1 := by nlinarith [sq_nonneg Y]
  have h2 : 3*S+1 ≤ (sieveRank N : ℝ)+1 := by nlinarith [sq_nonneg (Y-1)]
  have hmain : 1/W^9 ≤ Real.exp (-3*S) := by
    calc
      _ = Real.exp (-Real.log (W^9)) := by rw [Real.exp_neg,Real.exp_log (pow_pos hW _),one_div]
      _ = Real.exp (-9*Y) := by rw [Real.log_pow]; push_cast; congr 1; dsimp [Y]; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hscale : W^9 ≤ (1/4:ℝ)*(N:ℝ)^(1/6:ℝ) := by
    simpa only [W,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg N) _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using hpow
  have hw9 : 0 < W^9 := pow_pos hW _
  have haux : (N:ℝ)^(1/6:ℝ) * (4*W^9) ≤ len := by
    calc _ ≤ (N:ℝ)^(1/6:ℝ) * (N:ℝ)^(1/6:ℝ) :=
           mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
         _ = (N:ℝ)^(1/3:ℝ) := by rw [← Real.rpow_add hnp]; norm_num
         _ ≤ _ := hlen
  have hround' : ((z:ℝ)^(2*sieveRank N+1))^2 ≤ (len:ℝ)/(4*W^9) :=
    (hround z hz hzLog).trans ((le_div_iff₀ (by positivity)).mpr haux)
  have hgain := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmain (by norm_num : (0:ℝ)≤2)) (Nat.cast_nonneg len)
  have hsieve := L.sieve_density_lower hz hp hmax hn hab hpar start len (sieveRank N) h1 h2
  change (len:ℝ) * (Real.exp (-3*S)/2) - _ ≤ _ at hsieve
  have heq : (len:ℝ)*((1/W^9)/2) = 2*((len:ℝ)/(4*W^9)) := by ring
  rw [heq] at hgain
  change (len:ℝ)/(4*W^9) ≤ _
  linarith

/-- Sieve counts differ from their product-density main term by every fixed logarithmic saving. -/
private theorem eventual_sieve_errors (A : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (L : AffinePair) (P : Finset ℕ) (z start len : ℕ),
      (∀ p ∈ P, (L.roots p).card ≤ 2) → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ z) →
      1 ≤ z → z ≤ N → Real.log z ≤ (Real.log N)^(1/5:ℝ) → (N:ℝ)^(1/3:ℝ) ≤ len →
      |((L.survivors P start len).card : ℝ) - (len:ℝ)*(∏ p ∈ P, (1-L.density p))| ≤
        (len:ℝ)/(Real.log N)^A ∧
      L.truncatedCount P start len (2*sieveRank N) - (L.survivors P start len).card ≤ (len:ℝ)/(Real.log N)^A := by
  let K := A+1
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hscale := (isLittleO_log_rpow_rpow_atTop (K:ℝ) (by norm_num : (0:ℝ)<1/6)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [reciprocal_bound,rounding_bound,ht.eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop ((K:ℝ)+1),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hscale,
    Filter.eventually_ge_atTop (2:ℕ)] with N hrec hround hlog hll hscaleN hN
  intro L P z start len hroots hp hmax hz hzN hzLog hlen
  let W := Real.log (N:ℝ)
  let Y := Real.log W
  let S := ∑ p ∈ P, L.density p
  let r := sieveRank N
  change 4 ≤ W at hlog
  change (K:ℝ)+1 ≤ Y at hll
  have hW : 0<W := by linarith
  have hnpos : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hKn := Nat.cast_nonneg K (α:=ℝ)
  have hy1 : 1 ≤ Y := by linarith
  have hS : 0≤S := sum_nonneg fun p h => (L.density_bounds (hp p h)).1
  have hSY : S ≤ 3*Y :=
    (L.sum_density_of_roots_le hroots hp (fun p h => (hmax p h).trans hzN)).trans hrec
  have hr : 50*Y^2 ≤ (r:ℝ) := Nat.le_ceil _
  have hrr : 0 < r := by
    have : (0:ℝ)<r := by nlinarith [sq_nonneg (Y-1)]
    exact_mod_cast this
  have hsq : 4*S^2 ≤ (r:ℝ) := by nlinarith [pow_le_pow_left₀ hS hSY 2,sq_nonneg Y]
  have hlin : S ≤ 2*(r:ℝ)+1 := by nlinarith [sq_nonneg (Y-1)]
  have hKY : (K:ℝ)*Y ≤ (r:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right (by linarith : (K:ℝ) ≤ Y) (by linarith : 0≤Y)
    nlinarith
  have hExp : Real.exp (-(r:ℝ)) ≤ 1/W^K := by
    rw [one_div,←Real.exp_log (pow_pos hW K),←Real.exp_neg,Real.log_pow]
    exact Real.exp_le_exp.mpr (by change _ ≤ -((K:ℝ)*Y); linarith)
  have hodd := (odd_factorial_tail hS hrr hsq hlin).trans hExp
  have heven : S^(2*r+2)/((2*r+2).factorial:ℝ) ≤ 1/W^K := by
    have he := even_factorial_tail hS (u:=r+1) (by omega) (by push_cast; linarith)
    rw [show 2*(r+1)=2*r+2 by ring] at he
    apply he.trans
    apply le_trans _ hExp
    apply Real.exp_le_exp.mpr
    push_cast; linarith
  have hpf : W^K ≤ (N:ℝ)^(1/6:ℝ) := by
    simpa only [W,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg N) _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),one_mul] using hscaleN
  have hcost : ((z:ℝ)^(2*r+1))^2 ≤ (len:ℝ)/W^K := by
    apply (hround z hz hzLog).trans
    apply (le_div_iff₀ (pow_pos hW K)).mpr
    calc _ ≤ (N:ℝ)^(1/6:ℝ)*(N:ℝ)^(1/6:ℝ) :=
           mul_le_mul_of_nonneg_left hpf (Real.rpow_nonneg hnpos.le _)
         _ = (N:ℝ)^(1/3:ℝ) := by rw [←Real.rpow_add hnpos]; norm_num
         _ ≤ _ := hlen
  have hcost' : ((z:ℝ)^(2*r))^2 ≤ (len:ℝ)/W^K := by
    have hz1 : (1:ℝ) ≤ z := by exact_mod_cast hz
    exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hz1 (Nat.le_succ _)) 2).trans hcost
  have low := L.finite_sieve_lower hz hp hmax start len r
  have high := L.finite_sieve_upper hz hp hmax start len r
  have hLo := mul_le_mul_of_nonneg_left heven (Nat.cast_nonneg len)
  have hHi := mul_le_mul_of_nonneg_left hodd (Nat.cast_nonneg len)
  have hdouble : 2*((len:ℝ)/W^K) ≤ len/W^A := by
    rw [show K=A+1 from rfl,pow_succ]
    calc
      _ = ((len:ℝ)/W^A)*(2/W) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hW).mpr (by linarith))
  change (len:ℝ)*((∏ p ∈ P, (1-L.density p)) - S^(2*r+2)/_) - _ ≤ _ at low
  change _ ≤ (len:ℝ)*((∏ p ∈ P, (1-L.density p)) + S^(2*r+1)/_) + _ at high
  have heq : (len:ℝ)*(1/W^K) = (len:ℝ)/W^K := by ring
  rw [heq] at hLo hHi
  constructor
  · rw [abs_le]
    change -((len:ℝ)/W^A) ≤ _ ∧ _ ≤ (len:ℝ)/W^A
    constructor <;> linarith only [low,high,hLo,hHi,hcost,hcost',hdouble]
  · have hfour : 4*((len:ℝ)/W^K) ≤ len/W^A := by
      rw [show K=A+1 from rfl,pow_succ]
      calc _ = ((len:ℝ)/W^A)*(4/W) := by ring
           _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hW).mpr hlog)
    have hi := L.model_truncation_bound hp (2*r)
    rw [show (-1:ℝ)^(2*r)=1 by simp [pow_mul],one_mul] at hi
    have hir := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg len)
    have herr := (abs_le.mp (L.truncated_error hz hp hmax start len (2*r))).1
    change L.truncatedCount P start len (2*r) - (L.survivors P start len).card ≤ (len:ℝ)/W^A
    change (len:ℝ) * (truncation P L.density (2*r) - _) ≤ (len:ℝ)*(S^(2*r+1)/_) at hir
    linarith only [herr,hir,hLo,hHi,hcost,hcost',low,hfour]

/-- Sieve counts differ from their product-density main term by every fixed logarithmic saving. -/
theorem eventual_survivor_error (A : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (L : AffinePair) (P : Finset ℕ) (z start len : ℕ),
      (∀ p ∈ P, (L.roots p).card ≤ 2) → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ z) →
      1 ≤ z → z ≤ N → Real.log z ≤ (Real.log N)^(1/5:ℝ) → (N:ℝ)^(1/3:ℝ) ≤ len →
      |((L.survivors P start len).card : ℝ) - (len:ℝ)*(∏ p ∈ P, (1-L.density p))| ≤
        (len:ℝ)/(Real.log N)^A := by
  filter_upwards [eventual_sieve_errors A] with N hN
  intro L P z start len hroots hp hmax hz hzN hzLog hlen
  exact (hN L P z start len hroots hp hmax hz hzN hzLog hlen).1

theorem hit_nat {L : AffinePair} {p j : ℕ} (hj : L.a*j ≤ L.q₀) :
    L.hit p j ↔ p ∣ (L.p₀+L.b*j)*(L.q₀-L.a*j) := by
  have hv : L.value (j:ℤ) = (((L.p₀+L.b*j)*(L.q₀-L.a*j) : ℕ) : ℤ) := by
    simp only [value,Nat.cast_mul,Nat.cast_add,Nat.cast_sub hj]
  simp only [hit,hv,Int.natAbs_natCast]

/-- A full segment of solutions to the linear equation fits in both summand windows. -/
theorem segment {a b n s h : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hn : n ∈ Icc (2*s+2*h) (2*s+6*h)) (hsize : 2*(a*b) ≤ h) :
    ∃ p₀ q₀ : ℕ, a*p₀+b*q₀=n ∧ ∀ j < h/(a*b), a*j ≤ q₀ ∧
      a*(p₀+b*j) ∈ Icc s (s+4*h) ∧ b*(q₀-a*j) ∈ Icc s (s+4*h) ∧
      a*(p₀+b*j)+b*(q₀-a*j)=n := by
  let D := a*b
  have hD : 0 < D := Nat.mul_pos ha hb
  let ell := max s (n-(s+4*h))
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn
  have core (v : ℕ) (hl : ell ≤ v) (hu : v ≤ ell+2*h) :
      v ∈ Icc s (s+4*h) ∧ n-v ∈ Icc s (s+4*h) ∧ v ≤ n := by
    simp only [mem_Icc]
    dsimp only [ell] at hl hu
    omega
  let c := Nat.chineseRemainder hab 0 n
  have hc : (c:ℕ) < D := Nat.chineseRemainder_lt_mul hab 0 n ha.ne' hb.ne'
  let u := (c:ℕ) + D*(ell/D+1)
  have hurange : ell ≤ u ∧ u ≤ ell+h := by
    have hl := Nat.lt_mul_div_succ ell hD
    have hu := Nat.div_mul_le_self ell D
    have step : D*(ell/D+1) = ell/D*D + D := by ring
    change 2*D ≤ h at hsize
    dsimp only [u]
    omega
  have huN := (core u hurange.1 (by omega)).2.2
  have hDa : a ∣ D := dvd_mul_right a b
  have hDb : b ∣ D := dvd_mul_left b a
  have hsa : a ∣ D*(ell/D+1) := dvd_mul_of_dvd_left hDa _
  have hsb : b ∣ D*(ell/D+1) := dvd_mul_of_dvd_left hDb _
  have hau : a ∣ u := dvd_add (Nat.modEq_zero_iff_dvd.mp c.property.1) hsa
  have hbu : u ≡ n [MOD b] := by simpa only [u,Nat.add_zero] using c.property.2.add hsb.modEq_zero_nat
  let p₀ := u/a
  let q₀ := (n-u)/b
  have hpa : a*p₀ = u := Nat.mul_div_cancel' hau
  have hqb : b*q₀ = n-u := Nat.mul_div_cancel' hbu.dvd'
  refine ⟨p₀,q₀,by omega,?_⟩
  intro j hj
  have hDj : D*j ≤ h :=
    (Nat.mul_le_mul_left D hj.le).trans (by simpa only [Nat.mul_comm D] using Nat.div_mul_le_self h D)
  obtain ⟨hpI,hqI,hujn⟩ := core (u+D*j) (by omega) (by omega)
  have hAj : b*(a*j) = D*j := by dsimp [D]; ring
  have hle : a*j ≤ q₀ := Nat.le_of_mul_le_mul_left
    (by rw [hAj,hqb]; omega : b*(a*j) ≤ b*q₀) hb
  have hpa' : a*(p₀+b*j) = u+D*j := by rw [Nat.mul_add,hpa,←Nat.mul_assoc]
  have hqb' : b*(q₀-a*j) = n-(u+D*j) := by rw [Nat.mul_sub,hqb,hAj]; omega
  exact ⟨hle,hpa' ▸ hpI,hqb' ▸ hqI,by omega⟩

end AffinePair

noncomputable def modelFactor (P : Finset ℕ) : ℝ := (∏ p ∈ P, (1-1/(p:ℝ)))⁻¹

noncomputable def modelWeight (P : Finset ℕ) (n : ℕ) : ℝ :=
  if ∀ p ∈ P, ¬ p ∣ n then modelFactor P else 0

private theorem one_le_factor (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) : 1 ≤ modelFactor P := by
  have hpos (p : ℕ) (h : p ∈ P) : (0:ℝ) < 1-1/(p:ℝ) := by
    have ht : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr ht)
  apply (one_le_inv₀ (prod_pos hpos)).mpr
  exact fareyProdOne (fun p h => (hpos p h).le) (fun p _ => by
    have hz : (0:ℝ) ≤ 1/(p:ℝ) := by positivity
    linarith)

private theorem modelWeight_nonneg (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (n : ℕ) :
    0 ≤ modelWeight P n := by
  unfold modelWeight
  split
  · exact zero_le_one.trans (one_le_factor P hp)
  · exact le_rfl

private theorem modelWeight_upper :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, p ≤ N) → ∀ m : ℕ, modelWeight P m ≤ (Real.log N)^3 := by
  open ErdosStraus.PrimeEstimates.Mertens in
    filter_upwards [AffinePair.reciprocal_bound,Filter.eventually_ge_atTop (2:ℕ)] with N hN h2
    intro P hp hmax m
    have hs : P ⊆ primesUpTo N := fun p h => mem_primesUpTo.mpr ⟨hp p h,hmax p h⟩
    have hW := ErdosStraus.BrunHooley.euler_product_lower_of_sum_bound P (fun p => 1/(p:ℝ))
      (fun p h => ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hp p h).two_le)⟩)
      (primeReciprocalSum N) (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by positivity))
    have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1<N))
    have hsmall : (1/(Real.log N)^3 : ℝ) ≤ ∏ p ∈ P, (1-1/(p:ℝ)) := by
      apply le_trans _ hW
      calc
        _ = Real.exp (-Real.log ((Real.log N)^3)) := by rw [Real.exp_neg,Real.exp_log (pow_pos hlog _),one_div]
        _ ≤ _ := by rw [Real.log_pow]; push_cast; apply Real.exp_le_exp.mpr; linarith
    unfold modelWeight modelFactor
    split
    · have hpos : (0:ℝ) < 1/(Real.log N)^3 := by positivity
      simpa only [one_div,inv_inv] using (inv_le_inv₀ (hpos.trans_le hsmall) hpos).mpr hsmall
    · exact (pow_nonneg hlog.le _)

private def identityLine : AffinePair := ⟨0,1,0,1⟩

private theorem identity_hit (p n : ℕ) : identityLine.hit p n ↔ p ∣ n := by
  simp [identityLine,AffinePair.hit,AffinePair.value]

private theorem identity_roots {p : ℕ} (hp : p.Prime) : (identityLine.roots p).card = 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hh : identityLine.roots p = {0} := by
    ext t
    simp [AffinePair.mem_roots,identityLine,AffinePair.value]
  simp [hh]

private theorem model_mass_eq (P : Finset ℕ) (x h : ℕ) :
    ∑ m ∈ Ioc x (x+h), modelWeight P m =
      ((identityLine.survivors P (x+1) h).card:ℝ)*modelFactor P := by
  have he : identityLine.survivors P (x+1) h =
      (Ioc x (x+h)).filter (fun n => ∀ p ∈ P, ¬p ∣ n) := by
    have hi : Ico (x+1) (x+1+h) = Ioc x (x+h) := by
      ext n
      simp only [mem_Ico,mem_Ioc]
      omega
    unfold AffinePair.survivors
    rw [hi]
    apply filter_congr
    intro n _
    simp only [identity_hit]
  rw [he]
  unfold modelWeight
  rw [←sum_filter]
  simp

theorem model_mass_error (A : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (P : Finset ℕ) (z x h : ℕ),
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ z) → 1≤z → z≤N →
      Real.log z ≤ (Real.log N)^(1/5:ℝ) → (N:ℝ)^(1/3:ℝ) ≤ h →
      |(∑ m ∈ Ioc x (x+h), modelWeight P m) - (h:ℝ)| ≤ h/(Real.log N)^A := by
  filter_upwards [AffinePair.eventual_survivor_error (A+3),modelWeight_upper,
    Filter.eventually_ge_atTop (2:ℕ)] with N hcount hweight hN
  intro P z x h hp hmax hz hzN hlogz hh
  let V := ∏ p ∈ P, (1-1/(p:ℝ))
  have hV : 0 < V := prod_pos fun p h => by
    have hp1 : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp1)
  have hnorm : V*modelFactor P = 1 := mul_inv_cancel₀ hV.ne'
  have hdens : ∏ p ∈ P, (1-identityLine.density p) = V := by
    apply prod_congr rfl
    intro p h
    simp [AffinePair.density, identity_roots (hp p h)]
  have he := hcount identityLine P z (x+1) h
    (fun p h => (identity_roots (hp p h)).le.trans (by norm_num)) hp hmax hz hzN hlogz hh
  rw [hdens] at he
  have hone : ∀ p ∈ P, ¬p ∣ 1 := fun p h => (hp p h).not_dvd_one
  have hfac : modelFactor P ≤ (Real.log N)^3 := by
    simpa only [modelWeight,ite_eq_left hone] using hweight P hp (fun p h => (hmax p h).trans hzN) 1
  have hnon := le_trans (by norm_num : (0:ℝ)≤1) (one_le_factor P hp)
  have hlog := Real.log_pos (by exact_mod_cast (by omega : 1<N) : (1:ℝ)<N)
  let B := ((identityLine.survivors P (x+1) h).card : ℝ)
  have heq : B*modelFactor P - (h:ℝ) = (B-h*V)*modelFactor P := by
    rw [sub_mul,mul_assoc,hnorm,mul_one]
  rw [model_mass_eq]
  change |B*modelFactor P-(h:ℝ)| ≤ _
  calc
    _ = |B-h*V| * modelFactor P := by rw [heq,abs_mul,abs_of_nonneg hnon]
    _ ≤ ((h:ℝ)/(Real.log N)^(A+3)) * (Real.log N)^3 :=
      mul_le_mul he hfac hnon (by positivity)
    _ = _ := by rw [pow_add]; field_simp

private theorem block_eval {M a p s H : ℕ} (w : ℕ → ℝ) (ha : 0 < a) (hM : H < M)
    (hrange : a*p ∈ Icc s (s+H)) :
    blockWeight a s H w ((a*p-s : ℕ) : ZMod M) = w p := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hrange
  have hdiff : a*p-s ≤ H := by omega
  unfold blockWeight
  rw [ZMod.val_natCast_of_lt (hdiff.trans_lt hM), Nat.add_sub_of_le hl,
    ite_eq_left ⟨hdiff,dvd_mul_right a p⟩, Nat.mul_div_cancel_left _ ha]

private theorem block_nonneg {M : ℕ} (a s H : ℕ) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (x : ZMod M) :
    0 ≤ blockWeight a s H w x := by
  unfold blockWeight; split
  · exact hw _
  · exact le_rfl

open PolynomialTransfer in
theorem window_model_mass {a b n s h : ℕ} {P Q : Finset ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a.Coprime b)
    (hn : n ∈ Icc (2*s+2*h) (2*s+6*h)) (hsize : 2*(a*b) ≤ h)
    (hp : ∀ p ∈ P ∪ Q, p.Prime) :
    ∃ L : AffinePair, L.a=a ∧ L.b=b ∧ L.target=n ∧
      (((L.survivors (P ∪ Q) 0 (h/(a*b))).card : ℝ) / modulus h) ≤
        conv (blockWeight a s (4*h) (modelWeight P)) (blockWeight b s (4*h) (modelWeight Q))
          (residue (M := modulus h) s n) := by
  obtain ⟨p₀,q₀,hsum,hseg⟩ := AffinePair.segment ha hb hab hn hsize
  let L : AffinePair := ⟨a,b,p₀,q₀⟩
  refine ⟨L,rfl,rfl,hsum,?_⟩
  let T := L.survivors (P ∪ Q) 0 (h/(a*b))
  let index := fun j : ℕ => ((a*(p₀+b*j)-s : ℕ) : ZMod (modulus h))
  let F := blockWeight (M := modulus h) a s (4*h) (modelWeight P)
  let G := blockWeight (M := modulus h) b s (4*h) (modelWeight Q)
  let target := residue (M := modulus h) s n
  have hP : ∀ p ∈ P, p.Prime := fun p hp' => hp p (mem_union_left _ hp')
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp' => hp p (mem_union_right _ hp')
  have hM : 4*h < modulus h := by unfold modulus; omega
  have hjlt {j : ℕ} (hj : j ∈ T) : j < h/(a*b) := by
    have hmem := (mem_filter.mp hj).1
    simpa only [Nat.zero_add] using (mem_Ico.mp hmem).2
  have hindex {j : ℕ} (hj : j ∈ T) : (index j).val = a*(p₀+b*j)-s := by
    have bound := mem_Icc.mp (hseg j (hjlt hj)).2.1
    exact ZMod.val_natCast_of_lt (by omega)
  have hinj : Set.InjOn index (↑T : Set ℕ) := by
    intro i hi j hj he
    have hval := congrArg ZMod.val he
    rw [hindex hi,hindex hj] at hval
    have hr₁ := mem_Icc.mp (hseg i (hjlt hi)).2.1
    have hr₂ := mem_Icc.mp (hseg j (hjlt hj)).2.1
    have hshift := Nat.mul_left_cancel ha (by omega : a*(p₀+b*i) = a*(p₀+b*j))
    exact Nat.mul_left_cancel hb (Nat.add_left_cancel hshift)
  have hweight {j : ℕ} (hj : j ∈ T) : 1 ≤ F (index j)*G (target-index j) := by
    obtain ⟨hnat,hr₁,hr₂,heq⟩ := hseg j (hjlt hj)
    have hnot (p : ℕ) (hmem : p ∈ P ∪ Q) : ¬p ∣ (p₀+b*j)*(q₀-a*j) :=
      fun h => (mem_filter.mp hj).2 p hmem ((L.hit_nat hnat).mpr h)
    have h₁ : ∀ p ∈ P, ¬p ∣ p₀+b*j := fun p h hp' => hnot p (mem_union_left _ h) (dvd_mul_of_dvd_left hp' _)
    have h₂ : ∀ p ∈ Q, ¬p ∣ q₀-a*j := fun p h hp' => hnot p (mem_union_right _ h) (dvd_mul_of_dvd_right hp' _)
    have hi := mem_Icc.mp hr₁
    have hj' := mem_Icc.mp hr₂
    have hoff : (a*(p₀+b*j)-s) + (b*(q₀-a*j)-s) = n-2*s := by omega
    have hidx : target-index j = ((b*(q₀-a*j)-s : ℕ) : ZMod (modulus h)) := by
      apply sub_eq_iff_eq_add.mpr
      change ((n-2*s : ℕ) : ZMod (modulus h)) = _ + _
      rw [← Nat.cast_add]
      exact congrArg _ (hoff.symm.trans (Nat.add_comm ..))
    dsimp only [F,G,index]
    rw [show target-((a*(p₀+b*j)-s : ℕ) : ZMod (modulus h)) = _ from hidx,
      block_eval _ ha hM hr₁,block_eval _ hb hM hr₂,modelWeight,modelWeight,ite_eq_left h₁,ite_eq_left h₂]
    exact one_le_mul_of_one_le_of_one_le (one_le_factor P hP) (one_le_factor Q hQ)
  change (T.card : ℝ)/(modulus h : ℝ) ≤ (∑ x, F x*G (target-x))/(modulus h : ℝ)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc (T.card : ℝ) = ∑ _j ∈ T, 1 := by simp
       _ ≤ ∑ x, F x*G (target-x) := by
         apply sum_le_sum_of_injOn index hinj (subset_univ _)
         · exact fun j hj => hweight hj
         · exact fun x _ _ => mul_nonneg (block_nonneg _ _ _ _ (modelWeight_nonneg P hP) x)
             (block_nonneg _ _ _ _ (modelWeight_nonneg Q hQ) _)

private theorem coefficient_product {N c a b : ℕ} (ha : a ∈ coefficients N c)
    (hb : b ∈ coefficients N c) : ((a*b : ℕ) : ℝ) ≤ (Real.log N)^(2*c) := by
  have hf := Nat.floor_le (pow_nonneg (Real.log_natCast_nonneg N) c)
  have haR := (Nat.cast_le (α:=ℝ)).mpr (mem_Icc.mp ha).2
  have hbR := (Nat.cast_le (α:=ℝ)).mpr (mem_Icc.mp hb).2
  rw [Nat.cast_mul,show 2*c = c+c by omega, pow_add]
  exact mul_le_mul (haR.trans hf) (hbR.trans hf) (Nat.cast_nonneg _) (pow_nonneg (Real.log_natCast_nonneg _) _)

private theorem segment_length (c : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ a ∈ coefficients N c, ∀ b ∈ coefficients N c,
      2*(a*b) ≤ width N ∧ (N:ℝ)^(1/3:ℝ) ≤ ((width N / (a*b) : ℕ) : ℝ) ∧
      width N ≤ 2*(a*b)*(width N/(a*b)) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (↑(2*c : ℕ) : ℝ) (by norm_num : (0:ℝ)<1/6)).bound
    (by norm_num : (0:ℝ)<1/16)
  filter_upwards [Filter.eventually_ge_atTop (144:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hsmall] with N hN hs
  intro a ha b hb
  let D := a*b
  let h := width N
  have hDpos : 0 < D := Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1
  have hD : (D:ℝ) ≤ (Real.log N)^(2*c) := coefficient_product ha hb
  have hnpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1≤N)
  have hlog : (Real.log N)^(2*c) ≤ (1/16:ℝ)*(N:ℝ)^(1/6:ℝ) := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg N) _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using hs
  have hroot12 : 12 ≤ Nat.sqrt N := by
    simpa only [show Nat.sqrt 144 = 12 from Nat.sqrt_eq' 12] using Nat.sqrt_le_sqrt hN
  have hroot : Real.sqrt N ≤ 8*(h:ℝ) := by
    have hi : Nat.sqrt N + 1 ≤ 8*h := by dsimp [h,width]; omega
    exact (Real.real_sqrt_lt_nat_sqrt_succ (a:=N)).le.trans (by exact_mod_cast hi)
  have hpow : 16*(D:ℝ)*(N:ℝ)^(1/3:ℝ) ≤ 8*(h:ℝ) := by
    calc
      _ ≤ (N:ℝ)^(1/6:ℝ) * (N:ℝ)^(1/3:ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hnpos.le _)
      _ = Real.sqrt N := by rw [← Real.rpow_add hnpos,Real.sqrt_eq_rpow]; norm_num
      _ ≤ _ := hroot
  have hmin : 2*D ≤ h := by
    have hunit : (1:ℝ) ≤ (N:ℝ)^(1/3:ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hm := mul_le_mul_of_nonneg_left hunit (show 0 ≤ 16*(D:ℝ) by positivity)
    exact_mod_cast (by linarith : 2*(D:ℝ) ≤ h)
  have hquot : 1 ≤ h/D := (Nat.le_div_iff_mul_le hDpos).mpr (by omega)
  have hupper : h ≤ 2*D*(h/D) := by
    have hround := Nat.lt_mul_div_succ h hDpos
    have hDmul : D ≤ D*(h/D) := Nat.le_mul_of_pos_right _ hquot
    rw [Nat.mul_add,Nat.mul_one] at hround
    nlinarith
  have hupperR : (h:ℝ) ≤ 2*(D:ℝ)*((h/D : ℕ) : ℝ) := by exact_mod_cast hupper
  have hscale : (2*(D:ℝ))*(N:ℝ)^(1/3:ℝ) ≤ 2*(D:ℝ)*((h/D:ℕ):ℝ) := by linarith
  exact ⟨hmin, le_of_mul_le_mul_left hscale (by positivity), hupper⟩

open PolynomialTransfer in
theorem eventual_model_floor (c : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ a ∈ coefficients N c, ∀ b ∈ coefficients N c,
      a.Coprime b → ∀ (s n z : ℕ) (P Q : Finset ℕ), n.Coprime (a*b) → n % 2 = (a+b) % 2 →
      n ∈ Icc (2*s+2*width N) (2*s+6*width N) →
      (∀ p ∈ P ∪ Q, p.Prime) → (∀ p ∈ P ∪ Q, p ≤ z) → 1 ≤ z → z ≤ N →
      Real.log z ≤ (Real.log N)^(1/5:ℝ) →
      1/(72*(Real.log N)^(2*c+9)) ≤
        conv (blockWeight a s (4*width N) (modelWeight P)) (blockWeight b s (4*width N) (modelWeight Q))
          (residue (M := modulus (width N)) s n) := by
  filter_upwards [segment_length c,AffinePair.eventual_survivors,Filter.eventually_ge_atTop (144:ℕ)]
    with N hsegment hsieve hN
  intro a ha b hb hab s n z P Q hn hpar hnI hp hmax hz hzN hzLog
  let h := width N
  let len := h/(a*b)
  obtain ⟨hsize,hlen,hcover⟩ := hsegment a ha b hb
  obtain ⟨L,hLa,hLb,hLt,hconv⟩ := window_model_mass (mem_Icc.mp ha).1 (mem_Icc.mp hb).1 hab hnI hsize hp
  have hS := hsieve L (P ∪ Q) z 0 len (by simpa [hLa,hLb] using hab)
    (by simpa [hLt,hLa,hLb] using hn) (by simpa [hLt,hLa,hLb] using hpar) hp hmax hz hzN hzLog hlen
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<N))
  have hh : 0 < h := (width_geometry hN).1
  have hdeg : (modulus h : ℝ) ≤ 9*(h:ℝ) := by
    exact_mod_cast (by unfold modulus; omega : modulus h ≤ 9*h)
  have hcoverR : (h:ℝ) ≤ 2*((a*b : ℕ):ℝ)*len := by exact_mod_cast hcover
  have hmain : (modulus h : ℝ) ≤ 18*(Real.log N)^(2*c)*len := by
    have hm := mul_le_mul_of_nonneg_right (coefficient_product ha hb) (Nat.cast_nonneg len)
    linarith
  have hnorm : 1/(72*(Real.log N)^(2*c+9)) ≤ ((len:ℝ)/(4*(Real.log N)^9))/(modulus h) := by
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [pow_add]
    have hbnd := mul_le_mul_of_nonneg_left hmain (show (0:ℝ) ≤ 4*(Real.log N)^9 by positivity)
    linarith
  exact (hnorm.trans (div_le_div_of_nonneg_right hS (Nat.cast_nonneg _))).trans hconv

private theorem block_upper {M : ℕ} (a s H : ℕ) (w : ℕ → ℝ) {U : ℝ} (hU : 0 ≤ U)
    (hw : ∀ m ≤ s+H, w m ≤ U) (x : ZMod M) : blockWeight a s H w x ≤ U := by
  unfold blockWeight
  split
  · rename_i hr
    exact hw _ ((Nat.div_le_self _ _).trans (Nat.add_le_add_left hr.1 s))
  · exact hU

open PolynomialTransfer in
private theorem prime_block_energy {N s : ℕ} (hN : 2 ≤ N) (hs : s ∈ starts N) (b : ℕ) :
    E (fun x => primeBlock b s (width N) x ^ 2) ≤ 4*(Real.log N)^2 := by
  have hl := Real.log_natCast_nonneg N
  have hsum : s+4*width N ≤ 2*N := by
    have h := (mem_Icc.mp hs).2
    have h₁ : 4*width N ≤ Nat.sqrt N := by unfold width; omega
    have := Nat.sqrt_le_self N
    omega
  have hlog2 : Real.log (2:ℝ) ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hupper (m : ℕ) (hm : m ≤ s+4*width N) : primeWeight m ≤ 2*Real.log N := by
    unfold primeWeight
    split
    · rename_i hp
      have hs' := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < m)
        (by exact_mod_cast hm.trans hsum : (m:ℝ) ≤ 2*(N:ℝ))
      rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : N≠0))] at hs'
      linarith
    · linarith
  have hprime (m : ℕ) : 0 ≤ primeWeight m := by unfold primeWeight; split <;> simp [Real.log_natCast_nonneg]
  calc
    _ ≤ E (fun _ : ZMod (modulus (width N)) => (2*Real.log N)^2) := Emono (fun x =>
      pow_le_pow_left₀ (block_nonneg _ _ _ _ hprime x) (block_upper b s _ _ (by linarith) hupper x) 2)
    _ = _ := by rw [Econst]; ring

open PolynomialTransfer in
private theorem model_block_energy :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (a s : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, p ≤ N) →
      E (fun x : ZMod (modulus (width N)) => blockWeight a s (4*width N) (modelWeight P) x ^ 2)
        ≤ (Real.log N)^6 := by
  filter_upwards [modelWeight_upper] with N hu
  intro a s P hp hN
  calc
    _ ≤ E (fun _ : ZMod (modulus (width N)) => ((Real.log N)^3)^2) :=
      Emono (fun x => pow_le_pow_left₀ (block_nonneg _ _ _ _ (modelWeight_nonneg P hp) _)
        (block_upper _ _ _ _ (pow_nonneg (Real.log_natCast_nonneg N) _)
          (fun m _ => hu P hp hN m) x) 2)
    _ = _ := by rw [Econst,← pow_mul]

private theorem error_budget {l A B : ℝ} (hl : 1 ≤ l) (c k : ℕ)
    (hA : A ≤ 4*l^2) (hB : B ≤ l^6) :
    2 * ((2/l^(k+2*c+12))^2 * A + (2/l^(k+2*c+12))^2 * B) ≤
      (207360/l^k) * (1/(72*l^(2*c+9)))^2 := by
  let K := k+2*c+12
  let J := 2*c+9
  have hlp : 0 < l := by linarith
  have hh := pow_le_pow_right₀ hl (by norm_num : 2 ≤ 6)
  have hsum : A+B ≤ 5*l^6 := by linarith
  have hpow : l^(6+(k+2*J)) ≤ l^(K*2) := pow_le_pow_right₀ hl (by dsimp [K,J]; omega)
  calc
    _ = 2*(2/l^K)^2*(A+B) := by ring
    _ ≤ 2*(2/l^K)^2*(5*l^6) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 40*l^6/l^(K*2) := by rw [pow_mul,div_pow]; ring
    _ ≤ 40/l^(k+2*J) := by
      apply (div_le_div_iff₀ (pow_pos hlp _) (pow_pos hlp _)).mpr
      rw [pow_add] at hpow
      linarith
    _ = _ := by
      change 40/l^(k+2*J) = (207360/l^k)*(1/(72*l^J))^2
      rw [pow_add,show 2*J = J*2 by omega,pow_mul]
      field_simp
      ring

/-- A discrete linear-phase estimate for Mangoldt sums on almost all starting points. -/
def MangoldtApproximation : Prop :=
  ∀ c k : ℕ, ∃ D : ℝ, 0 < D ∧ ∃ T : ℕ, ∀ N : ℕ, T ≤ N → 2 ≤ N →
    ∀ a ∈ coefficients N c, ∃ badStarts : Finset ℕ,
      (badStarts.card : ℝ) ≤ D*N/(Real.log N)^k ∧
      ∀ s ∈ starts N, s ∉ badStarts → ∃ z : ℕ, ∃ P : Finset ℕ,
        1 ≤ z ∧ z ≤ N ∧ Real.log z ≤ (Real.log N)^(1/5:ℝ) ∧
        (∀ p ∈ P, p.Prime ∧ p ≤ z) ∧ ∀ r : ZMod (modulus (width N)),
        ‖PolynomialTransfer.F (mangoldtBlock a s (width N)) r -
          PolynomialTransfer.F (blockWeight a s (4*width N) (modelWeight P)) r‖ ≤ 1/(Real.log N)^k

theorem comparisons_of_mangoldt (hm : MangoldtApproximation) : DyadicComparisons := by
  intro c k
  let K := k+2*c+12
  obtain ⟨D,hD,T,hfourier⟩ := hm c K
  let C := 2*D+207360
  have hC : 0<C := by dsimp [C]; linarith
  have hlarge := (eventual_model_floor c).and ((prime_power_log_saving K).and model_block_energy)
  obtain ⟨T₁,hT₁⟩ := Filter.eventually_atTop.mp hlarge
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨T₂,hT₂⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop 1)
  refine ⟨C,hC,max T (max T₁ T₂),?_⟩
  intro N hTN hN a ha b hb hab
  have hT : T≤N := by omega
  obtain ⟨hfloor,hpowers,hmodelE⟩ := hT₁ N (by omega)
  have hlog : 1 ≤ Real.log (N:ℝ) := hT₂ N (by omega)
  have hlogpos : 0 < Real.log (N:ℝ) := by linarith
  obtain ⟨Ba,hBa,H₁⟩ := hfourier N hT hN a ha
  obtain ⟨Bb,hBb,H₂⟩ := hfourier N hT hN b hb
  refine ⟨Ba ∪ Bb,?_,?_⟩
  · have hcard : ((Ba ∪ Bb).card : ℝ) ≤ (Ba.card:ℝ)+Bb.card := by exact_mod_cast card_union_le Ba Bb
    have hKk : (Real.log N)^k ≤ (Real.log N)^K := pow_le_pow_right₀ hlog (by dsimp [K]; omega)
    calc _ ≤ _ := hcard.trans (add_le_add hBa hBb)
         _ = (2*D)*N/(Real.log N)^K := by ring
         _ ≤ (2*D)*N/(Real.log N)^k := div_le_div_of_nonneg_left (by positivity) (pow_pos hlogpos _) hKk
         _ ≤ _ := div_le_div_of_nonneg_right
           (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Nat.cast_nonneg N)) (pow_nonneg hlogpos.le _)
  · intro s hs hgood
    obtain ⟨za,P,hza,hzaN,hzaLog,hP,hf⟩ := H₁ s hs (fun h => hgood (mem_union_left _ h))
    obtain ⟨zb,Q,hzb,hzbN,hzbLog,hQ,hg⟩ := H₂ s hs (fun h => hgood (mem_union_right _ h))
    let u := blockWeight (M := modulus (width N)) a s (4*width N) (modelWeight P)
    let v := blockWeight (M := modulus (width N)) b s (4*width N) (modelWeight Q)
    let t := 1/(72*(Real.log N)^(2*c+9))
    let δ := 2/(Real.log N)^K
    have herrA := hpowers a (mem_Icc.mp ha).1 s hs
    have herrB := hpowers b (mem_Icc.mp hb).1 s hs
    refine ⟨u,v,t,δ,δ,by dsimp [t]; positivity,?_,?_,?_,?_⟩
    · intro n _ hnI hcop hpar
      apply hfloor a ha b hb hab s n (max za zb) P Q hcop hpar hnI
      · intro p hp
        rcases mem_union.mp hp with h | h
        · exact (hP p h).1
        · exact (hQ p h).1
      · intro p hp
        rcases mem_union.mp hp with h | h
        · exact le_max_of_le_left (hP p h).2
        · exact le_max_of_le_right (hQ p h).2
      · exact le_max_of_le_left hza
      · exact max_le hzaN hzbN
      · rcases le_total za zb with h | h
        · simpa [max_eq_right h] using hzbLog
        · simpa [max_eq_left h] using hzaLog
    · intro r
      exact (norm_sub_le_norm_sub_add_norm_sub _ (PolynomialTransfer.F (mangoldtBlock a s (width N)) r) _).trans
        ((add_le_add (herrA r) (hf r)).trans_eq (by dsimp [δ]; ring))
    · intro r
      exact (norm_sub_le_norm_sub_add_norm_sub _ (PolynomialTransfer.F (mangoldtBlock b s (width N)) r) _).trans
        ((add_le_add (herrB r) (hg r)).trans_eq (by dsimp [δ]; ring))
    · have hcost := error_budget hlog c k (prime_block_energy hN hs b)
        (hmodelE a s P (fun p h => (hP p h).1) (fun p h => (hP p h).2.trans hzaN))
      apply hcost.trans
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact div_le_div_of_nonneg_right (by dsimp [C]; linarith) (pow_nonneg hlogpos.le _)

def sourceInterval (a s H : ℕ) : Finset ℕ := Ioc ((s-1)/a) ((s+H)/a)

theorem mem_sourceInterval {a s H m : ℕ} (ha : 0<a) (hs : 0<s) :
    m ∈ sourceInterval a s H ↔ a*m ∈ Icc s (s+H) := by
  simp only [sourceInterval,mem_Ioc,mem_Icc,Nat.div_lt_iff_lt_mul ha,
    Nat.le_div_iff_mul_le ha,Nat.mul_comm m a]
  omega

section Reindex

open PolynomialTransfer
variable {M : ℕ} [NeZero M]

private theorem character_add (r x y : ZMod M) : ch r (x+y) = ch r x * ch r y := by
  unfold ch
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

private theorem character_multiple (r x : ZMod M) (m : ℕ) :
    ch r (x*(m:ZMod M)) = (ch r x)^m := by
  induction m with
  | zero => simp [ch]
  | succ m ih => rw [Nat.cast_succ,mul_add,mul_one,character_add,ih,pow_succ]

theorem block_transform {a s H : ℕ} (ha : 0<a) (hs : 0<s) (hM : H<M)
    (w : ℕ → ℝ) (r : ZMod M) :
    F (blockWeight a s H w) r = ch r (-(s:ZMod M)) *
      ((∑ m ∈ sourceInterval a s H, (w m : ℂ)*(ch r (a:ZMod M))^m)/(M:ℂ)) := by
  let I := sourceInterval a s H
  let J := univ.filter (fun x : ZMod M => x.val ≤ H ∧ a ∣ s+x.val)
  let ix := fun m : ℕ => ((a*m-s : ℕ) : ZMod M)
  have hval {m : ℕ} (hm : m ∈ I) : (ix m).val = a*m-s := by
    have hbounds := mem_Icc.mp ((mem_sourceInterval ha hs).mp hm)
    exact ZMod.val_natCast_of_lt (by omega)
  have hinj : Set.InjOn ix (↑I : Set ℕ) := by
    intro m hm n hn he
    have em := congrArg ZMod.val he
    rw [hval hm,hval hn] at em
    have h₁ := mem_Icc.mp ((mem_sourceInterval ha hs).mp hm)
    have h₂ := mem_Icc.mp ((mem_sourceInterval ha hs).mp hn)
    exact Nat.mul_left_cancel ha (by omega)
  have himage : I.image ix = J := by
    ext x
    constructor
    · intro hx
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
      have hh := mem_Icc.mp ((mem_sourceInterval ha hs).mp hm)
      exact mem_filter.mpr ⟨mem_univ _, by rw [hval hm]; exact ⟨by omega, by
        rw [Nat.add_sub_of_le hh.1]; exact dvd_mul_right a m⟩⟩
    · intro hx
      obtain ⟨hle,hd⟩ := (mem_filter.mp hx).2
      let m := (s+x.val)/a
      have hm : a*m=s+x.val := Nat.mul_div_cancel' hd
      have hmi : m ∈ I := (mem_sourceInterval ha hs).mpr (mem_Icc.mpr ⟨by omega,by omega⟩)
      exact mem_image.mpr ⟨m,hmi,by dsimp only [ix]; rw [hm,Nat.add_sub_cancel_left,ZMod.natCast_zmod_val]⟩
  let term := fun x : ZMod M => (blockWeight a s H w x : ℂ) * ch r x
  have hsum : ∑ x, term x = ∑ x ∈ J, term x := by
    symm
    apply sum_subset (subset_univ J)
    intro x _ hx
    have hnot : ¬(x.val ≤ H ∧ a ∣ s+x.val) := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [term,blockWeight,hnot]
  calc
    _ = (∑ x ∈ J, term x)/(M:ℂ) := congrArg (fun z : ℂ => z/(M:ℂ)) hsum
    _ = (∑ m ∈ I, term (ix m))/(M:ℂ) := by rw [←himage, sum_image hinj]
    _ = _ := by
      rw [←mul_div_assoc,mul_sum]
      apply congrArg (fun z : ℂ => z/(M:ℂ))
      apply sum_congr rfl
      intro m hm
      have hbounds := (mem_sourceInterval ha hs).mp hm
      have hw : blockWeight a s H w (ix m) = w m := block_eval w ha hM hbounds
      have hix : ix m = -(s:ZMod M)+(a:ZMod M)*(m:ZMod M) := by
        dsimp only [ix]
        rw [Nat.cast_sub (mem_Icc.mp hbounds).1,Nat.cast_mul]
        abel
      dsimp only [term]
      rw [hw,hix,character_add,character_multiple]
      ring

theorem block_error_norm {a s H : ℕ} (ha : 0<a) (hs : 0<s) (hM : H<M)
    (w v : ℕ → ℝ) (r : ZMod M) :
    ‖F (blockWeight a s H w) r - F (blockWeight a s H v) r‖ =
      ‖∑ m ∈ sourceInterval a s H, ((w m - v m : ℝ) : ℂ)*(ch r (a:ZMod M))^m‖/(M:ℝ) := by
  rw [block_transform ha hs hM w,block_transform ha hs hM v,←mul_sub,norm_mul,cn,one_mul,
    ← sub_div,norm_div,Complex.norm_natCast,← sum_sub_distrib]
  simp only [Complex.ofReal_sub,sub_mul]

end Reindex

noncomputable def cutoff (X : ℕ) : ℕ := ⌈Real.exp ((Real.log X)^(1/10:ℝ))⌉₊

noncomputable def scalePrimes (X : ℕ) : Finset ℕ := (range (cutoff X)).filter Nat.Prime

private theorem cutoff_bounds :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ X : ℕ, 2 ≤ X → X ≤ N →
      1 ≤ cutoff X ∧ cutoff X ≤ N ∧ Real.log (cutoff X) ≤ (Real.log N)^(1/5:ℝ) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp ht).eventually_ge_atTop 2] with N hlog hu
  intro X hX hXN
  let w := (Real.log X)^(1/10:ℝ)
  let U := (Real.log N)^(1/10:ℝ)
  change 2 ≤ U at hu
  change 1 ≤ Real.log (N:ℝ) at hlog
  have hXpos : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  have hNpos : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hwU : w ≤ U := Real.rpow_le_rpow (Real.log_natCast_nonneg X)
    (Real.log_le_log hXpos (by exact_mod_cast hXN)) (by norm_num)
  have hUL : U ≤ Real.log N := by
    simpa [U] using Real.rpow_le_rpow_of_exponent_le hlog (by norm_num : (1/10:ℝ)≤1)
  have hE : 1 ≤ Real.exp w := Real.one_le_exp (Real.rpow_nonneg (Real.log_natCast_nonneg X) _)
  have hz : 0 < cutoff X := Nat.ceil_pos.mpr (Real.exp_pos _)
  refine ⟨hz,Nat.ceil_le.mpr ((Real.exp_le_exp.mpr (hwU.trans hUL)).trans_eq (Real.exp_log hNpos)),?_⟩
  have hceil := Nat.ceil_lt_add_one (Real.exp_pos w).le
  have hceil2 : (cutoff X : ℝ) ≤ 2*Real.exp w := by change (⌈Real.exp w⌉₊:ℝ) ≤ _; linarith
  have hh := Real.log_le_log (by exact_mod_cast hz : (0:ℝ)<cutoff X) hceil2
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hh
  have hU2 : U^2 = (Real.log N)^(1/5:ℝ) := by
    dsimp only [U]
    rw [←Real.rpow_two, ←Real.rpow_mul (Real.log_natCast_nonneg N)]
    norm_num
  rw [←hU2]
  nlinarith [Real.log_two_lt_d9,sq_nonneg (U-2)]

def baseScale (N a : ℕ) := N/(8*a)

def sourceLength (N a : ℕ) := (4*width N+1)/a+1

private theorem source_geometry (c T : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ a ∈ coefficients N c,
      let Y := baseScale N a
      let H := sourceLength N a
      T ≤ Y ∧ 2 ≤ Y ∧ Real.sqrt N ≤ (Y:ℝ) ∧ 8*a*Y ≤ N ∧ N ≤ 16*a*Y ∧
      H ≤ modulus (width N) ∧ ∀ j ∈ Icc 1 8,
      ((j*Y : ℕ):ℝ)^(17/36:ℝ) ≤ H ∧ (H:ℝ) ≤ ((j*Y : ℕ):ℝ)^(3/4:ℝ) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (c:ℝ) (by norm_num : (0:ℝ)<1/36)).bound
    (by norm_num : (0:ℝ)<1/32)
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hn.eventually hsmall,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp hn).eventually_ge_atTop 2,
    Filter.eventually_ge_atTop (max 144 (T^2))] with N hlog hpower hN
  intro a ha
  let Y := baseScale N a
  let H := sourceLength N a
  let h := width N
  have ha0 : 0<a := (mem_Icc.mp ha).1
  have hN144 : 144≤N := le_of_max_le_left hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1≤N)
  have hNpos : (0:ℝ)<N := by linarith
  change (2:ℝ) ≤ (N:ℝ)^(1/16:ℝ) at hpower
  have hA : (a:ℝ) ≤ (Real.log N)^c :=
    (Nat.cast_le.mpr (mem_Icc.mp ha).2).trans (Nat.floor_le (pow_nonneg (Real.log_natCast_nonneg N) _))
  have hL : (Real.log N)^c ≤ (1/32:ℝ)*(N:ℝ)^(1/36:ℝ) := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg N) _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using hlog
  have hcoeff : 32*(a:ℝ) ≤ (N:ℝ)^(1/36:ℝ) := by linarith
  have h8a : 8*a ≤ N := by
    have hle : (N:ℝ)^(1/36:ℝ) ≤ N := by
      simpa using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1/36:ℝ)≤1)
    exact_mod_cast (by linarith : 8*(a:ℝ) ≤ N)
  have hd : 0 < 8*a := by omega
  have hY1 : 1 ≤ Y := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hYn : 8*a*Y ≤ N := Nat.mul_div_le _ _
  have hNY : N ≤ 16*a*Y := by
    have hi := Nat.lt_mul_div_succ N hd
    change N < (8*a)*(Y+1) at hi
    rw [Nat.mul_add,Nat.mul_one] at hi
    have hlow : 8*a ≤ (8*a)*Y := Nat.le_mul_of_pos_right _ hY1
    nlinarith
  have hNYR : (N:ℝ) ≤ 16*(a:ℝ)*Y := by exact_mod_cast hNY
  have hcoef4 : 16*(a:ℝ) ≤ (N:ℝ)^(1/4:ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1/36:ℝ)≤1/4)
    linarith
  have hYlb : (N:ℝ)^(3/4:ℝ) ≤ Y := by
    apply le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hNpos (1/4:ℝ))
    calc
      _ = (N:ℝ) := by rw [←Real.rpow_add hNpos]; norm_num
      _ ≤ _ := hNYR.trans (mul_le_mul_of_nonneg_right hcoef4 (Nat.cast_nonneg Y))
  have hsqrtY : Real.sqrt N ≤ (Y:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1/2:ℝ)≤3/4)).trans hYlb
  have hTle : (T:ℝ) ≤ Real.sqrt N := (Real.le_sqrt (Nat.cast_nonneg T) (Nat.cast_nonneg N)).mpr
    (by exact_mod_cast (le_of_max_le_right hN))
  have h12 : 12 ≤ Nat.sqrt N := by
    simpa only [show Nat.sqrt 144 = 12 from Nat.sqrt_eq' 12] using Nat.sqrt_le_sqrt hN144
  have hHup : H ≤ 4*h+2 := by
    have hdiv := Nat.div_le_self (4*h+1) a
    change (4*h+1)/a+1 ≤ _
    omega
  have hroot : 4*h ≤ Nat.sqrt N := by dsimp [h,width]; omega
  have hs8 : Real.sqrt N ≤ 8*(h:ℝ) := (Real.real_sqrt_lt_nat_sqrt_succ (a:=N)).le.trans (by
    exact_mod_cast (by dsimp [h,width]; omega : Nat.sqrt N+1 ≤ 8*h))
  have hHlo : 4*h+1 < a*H := Nat.lt_mul_div_succ _ ha0
  have hHloR : 4*(h:ℝ)+1 < (a:ℝ)*H := by exact_mod_cast hHlo
  have hleft : (N:ℝ)^(17/36:ℝ) ≤ H := by
    have hpt : 2*(a:ℝ)*(N:ℝ)^(17/36:ℝ) ≤ Real.sqrt N := by
      calc _ ≤ (N:ℝ)^(1/36:ℝ)*(N:ℝ)^(17/36:ℝ) :=
             mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hNpos.le _)
           _ = _ := by rw [←Real.rpow_add hNpos,Real.sqrt_eq_rpow]; norm_num
    apply le_of_mul_le_mul_left ?_ (show (0:ℝ) < 2*(a:ℝ) by positivity)
    linarith
  have hHupR : (H:ℝ) ≤ Real.sqrt N+2 := by
    have hp : 4*(h:ℝ) ≤ Real.sqrt N := (by exact_mod_cast hroot : 4*(h:ℝ) ≤ Nat.sqrt N).trans Real.nat_sqrt_le_real_sqrt
    have he : (H:ℝ) ≤ 4*(h:ℝ)+2 := by exact_mod_cast hHup
    linarith
  have hs2 : 2 ≤ Real.sqrt (N:ℝ) :=
    (Real.le_sqrt (by norm_num : (0:ℝ)≤2) hNpos.le).mpr (by norm_num; linarith)
  refine ⟨by exact_mod_cast hTle.trans hsqrtY, by exact_mod_cast hs2.trans hsqrtY,
    hsqrtY,hYn,hNY,by dsimp [modulus]; have := (width_geometry hN144).1; dsimp only [h] at hHup; omega,?_⟩
  intro j hj
  obtain ⟨hj1,hj8⟩ := mem_Icc.mp hj
  have hjY : j*Y ≤ N := (Nat.mul_le_mul_right Y (by have := Nat.le_mul_of_pos_right 8 ha0; omega : j ≤ 8*a)).trans hYn
  have hYj : Y ≤ j*Y := Nat.le_mul_of_pos_left _ hj1
  constructor
  · exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hjY) (by norm_num : (0:ℝ)≤17/36)).trans hleft
  · calc
      (H:ℝ) ≤ 2*Real.sqrt N := by linarith
      _ ≤ (N:ℝ)^(1/16:ℝ)*Real.sqrt N := mul_le_mul_of_nonneg_right hpower (Real.sqrt_nonneg _)
      _ = ((N:ℝ)^(3/4:ℝ))^(3/4:ℝ) := by
        rw [Real.sqrt_eq_rpow,←Real.rpow_add hNpos,←Real.rpow_mul hNpos.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) (hYlb.trans (by exact_mod_cast hYj)) (by norm_num)

private def pullStarts (a : ℕ) (B : Finset ℕ) : Finset ℕ :=
  B.biUnion (fun x => Ioc (a*x) (a*x+a))

private theorem card_pullStarts (a : ℕ) (B : Finset ℕ) : (pullStarts a B).card ≤ a*B.card := by
  calc
    _ ≤ ∑ x ∈ B, (Ioc (a*x) (a*x+a)).card := card_biUnion_le
    _ = _ := by simp [Nat.card_Ioc,Nat.mul_comm]

private theorem mem_pullStarts {a s : ℕ} {B : Finset ℕ} (ha : 0<a) (hs : 0<s)
    (hx : (s-1)/a ∈ B) : s ∈ pullStarts a B := by
  have hl := Nat.mul_div_le (s-1) a
  have hu := Nat.lt_mul_div_succ (s-1) ha
  rw [Nat.mul_add,Nat.mul_one] at hu
  exact mem_biUnion.mpr ⟨_,hx, mem_Ioc.mpr ⟨by omega,by omega⟩⟩

private theorem cover_start {N a Y s : ℕ} (ha : 0<a) (h₁ : 8*a*Y ≤ N)
    (h₂ : N ≤ 16*a*Y) (hs : s ∈ starts N) :
    ∃ j ∈ Icc 1 8, (s-1)/a ∈ Icc (j*Y) (2*(j*Y)) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hs
  let x := (s-1)/a
  have h₁' : 8*(a*Y) ≤ N := by nlinarith
  have hmin : Y ≤ x := (Nat.le_div_iff_mul_le ha).mpr (by rw [Nat.mul_comm]; omega)
  have hxy : a*x ≤ N := (Nat.mul_div_le (s-1) a).trans (by omega)
  have hmax : x ≤ 16*Y := Nat.le_of_mul_le_mul_left (by nlinarith : a*x ≤ a*(16*Y)) ha
  by_cases h2 : x ≤ 2*Y
  · exact ⟨1,mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  by_cases h4 : x ≤ 4*Y
  · exact ⟨2,mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  by_cases h8 : x ≤ 8*Y
  · exact ⟨4,mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  exact ⟨8,mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩

/-- Only a logarithmic neighborhood of the square-root scale occurs in the balanced representation windows. -/
def RootScale (b X H : ℕ) : Prop := Real.sqrt X ≤ (H:ℝ)*(Real.log X)^b ∧ (H:ℝ) ≤ Real.sqrt X*(Real.log X)^b

private theorem source_root_scale (c : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ a∈coefficients N c, ∀ j∈Icc 1 8,
      RootScale (c+2) (j*baseScale N a) (sourceLength N a) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlt := Real.tendsto_log_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) <1/2)).comp hn)
  filter_upwards [source_geometry c 0,hlt.eventually_ge_atTop (max 8 ((2:ℝ)^c)),Filter.eventually_ge_atTop (144:ℕ)]
    with N hgeom hlog hN
  intro a ha j hj
  let Y := baseScale N a
  let X := j*Y
  let H := sourceLength N a
  let l := Real.log (X:ℝ)
  obtain ⟨_,hY,hroot,hupper,hlower,_,_⟩ := hgeom a ha
  obtain ⟨hj₁,hj₈⟩ := mem_Icc.mp hj
  have ha₁ := (mem_Icc.mp ha).1
  have hYX : Y ≤ X := Nat.le_mul_of_pos_left Y hj₁
  have hXN : X ≤ N := (Nat.mul_le_mul_right Y (by have := Nat.le_mul_of_pos_right 8 ha₁; omega : j ≤8*a)).trans hupper
  have hNX : (N:ℝ) ≤16*(a:ℝ)*X := by
    have hh := hlower.trans (Nat.mul_le_mul_left (16*a) hYX)
    exact_mod_cast hh
  have hn0 : 0 <(N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx0 : 0 <(X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hsr : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr hn0
  have hcmp := Real.log_le_log hsr (hroot.trans (Nat.cast_le.mpr hYX))
  change Real.log (Real.sqrt N) ≤ l at hcmp
  change _ ≤ Real.log ((N:ℝ)^(1/2:ℝ)) at hlog
  rw [←Real.sqrt_eq_rpow] at hlog
  have hlmax := hlog.trans hcmp
  have hl8 : 8 ≤ l := le_of_max_le_left hlmax
  have hl2 : (2:ℝ)^c ≤ l := le_of_max_le_right hlmax
  have hLN : Real.log N ≤2*l := by rw [Real.log_sqrt hn0.le] at hcmp; linarith
  have hA : (a:ℝ) ≤(Real.log N)^c := (Nat.cast_le.mpr (mem_Icc.mp ha).2).trans
    (Nat.floor_le (pow_nonneg (Real.log_natCast_nonneg N) c))
  have hlp : 0 ≤ l := by linarith
  have hcoef : 8*(a:ℝ) ≤ l^(c+2) := calc
    _ ≤ 8*(2*l)^c := mul_le_mul_of_nonneg_left (hA.trans (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hLN _)) (by norm_num)
    _ = 8*(2:ℝ)^c*l^c := by rw [mul_pow]; ring
    _ ≤ (l*l)*l^c := mul_le_mul_of_nonneg_right (mul_le_mul hl8 hl2 (by positivity) hlp) (pow_nonneg hlp _)
    _ = _ := by rw [pow_add]; ring
  have h12 : 12 ≤ Nat.sqrt N := by simpa only [show Nat.sqrt 144=12 from Nat.sqrt_eq' 12] using Nat.sqrt_le_sqrt hN
  have hlo : Real.sqrt N ≤8*(width N:ℝ) := (Real.real_sqrt_lt_nat_sqrt_succ (a:=N)).le.trans
    (by exact_mod_cast (show Nat.sqrt N+1 ≤8*width N by dsimp only [width]; omega))
  have hwin := Nat.lt_mul_div_succ (4*width N+1) ha₁
  have hhlo : 4*(width N:ℝ)+1 < (a:ℝ)*H := by exact_mod_cast hwin
  have hHup : (H:ℝ) ≤2*Real.sqrt N := by
    have hleft : H ≤ Nat.sqrt N+2 := by
      have he := Nat.div_le_self (4*width N+1) a
      change (4*width N+1)/a+1 ≤ _
      dsimp only [width] at he ⊢; omega
    have h2 : 2 ≤ Real.sqrt (N:ℝ) := (Real.le_sqrt (by norm_num : (0:ℝ) ≤2) hn0.le).mpr (by norm_num; exact_mod_cast (show 4 ≤ N by omega))
    have hlr : (H:ℝ) ≤(Nat.sqrt N:ℝ)+2 := by exact_mod_cast hleft
    linarith only [hlr,Real.nat_sqrt_le_real_sqrt (a:=N),h2]
  have haR : (1:ℝ) ≤ a := by exact_mod_cast ha₁
  have hNrt : Real.sqrt N ≤4*(a:ℝ)*Real.sqrt X := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hx0.le]
    exact hNX.trans (mul_le_mul_of_nonneg_right (by nlinarith [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) a) haR]) hx0.le)
  constructor
  · change Real.sqrt X ≤ (H:ℝ)*l^(c+2)
    have hsmall := Real.sqrt_le_sqrt (Nat.cast_le.mpr hXN : (X:ℝ) ≤ N)
    linarith only [hsmall,hlo,hhlo,mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg H),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg (α:=ℝ) H)]
  · change (H:ℝ) ≤ Real.sqrt X*l^(c+2)
    linarith only [hHup,hNrt,mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg (X:ℝ))]

/-- Integer-start linear phases and initial subintervals of a fixed dyadic window.
The length range lies inside Theorem 1.1(ii) at epsilon equal to one twelfth. -/
def LinearDiscorrelation : Prop :=
  ∀ K : ℕ, ∃ D : ℝ, 0 < D ∧ ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → 2 ≤ X →
    (X:ℝ)^(17/36:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
    ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ D*X/(Real.log X)^K ∧
      ∀ x ∈ Icc X (2*X), x ∉ bad → ∀ t ≤ H, ∀ z : ℂ, ‖z‖=1 →
      ‖∑ m ∈ Ioc x (x+t),
        ((ArithmeticFunction.vonMangoldt m - modelWeight (scalePrimes X) m : ℝ) : ℂ)*z^m‖
          ≤ H/(Real.log X)^K

def RootLinearDiscorrelation : Prop :=
  ∀ b K : ℕ, ∃ D : ℝ, 0 < D ∧ ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → 2 ≤ X →
    (X:ℝ)^(17/36:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) → RootScale b X H →
    ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ D*X/(Real.log X)^K ∧
      ∀ x ∈ Icc X (2*X), x ∉ bad → ∀ t ≤ H, ∀ z : ℂ, ‖z‖=1 →
      ‖∑ m ∈ Ioc x (x+t),
        ((ArithmeticFunction.vonMangoldt m - modelWeight (scalePrimes X) m : ℝ) : ℂ)*z^m‖
          ≤ H/(Real.log X)^K

theorem mangoldt_of_root_linear (hd : RootLinearDiscorrelation) : MangoldtApproximation := by
  classical
  intro c k
  let K := k+1
  obtain ⟨D,hD,T,hdist⟩ := hd (c+2) K
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hall := (source_geometry c T).and (cutoff_bounds.and
    ((ht.eventually_ge_atTop (2*(2:ℝ)^k)).and ((Filter.eventually_ge_atTop (144:ℕ)).and (source_root_scale c))))
  obtain ⟨N₀,hall⟩ := Filter.eventually_atTop.mp hall
  refine ⟨8*D,by positivity,N₀,?_⟩
  intro N hN₀ hN a ha
  obtain ⟨hgeom,hcut,hlog,hN144,hwindow⟩ := hall N hN₀
  change 2*(2:ℝ)^k ≤ Real.log N at hlog
  let Y := baseScale N a
  let H := sourceLength N a
  let J := Icc 1 8
  have ha0 : 0<a := (mem_Icc.mp ha).1
  have hNpos : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hLN : 0<Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1<N))
  obtain ⟨hT,hY2,hroot,hupper,hlower,hHM,hscales⟩ := hgeom a ha
  have hdata (j : ↥J) := hdist (j.val*Y) H
    (hT.trans (Nat.le_mul_of_pos_left _ (mem_Icc.mp j.property).1))
    (hY2.trans (Nat.le_mul_of_pos_left _ (mem_Icc.mp j.property).1))
    (hscales j.val j.property).1 (hscales j.val j.property).2 (hwindow a ha j.val j.property)
  choose E hE hg using hdata
  let B := J.attach.biUnion fun j => pullStarts a (E j)
  have hX {j : ℕ} (hj : j ∈ J) :
      2 ≤ j*Y ∧ a*(j*Y) ≤ N ∧ (Real.log N)^k ≤ (Real.log (j*Y : ℕ))^K := by
    obtain ⟨hj1,hj8⟩ := mem_Icc.mp hj
    have hYj := Nat.le_mul_of_pos_left Y hj1
    have hsize : a*(j*Y) ≤ N := by
      calc _ ≤ a*(8*Y) := Nat.mul_le_mul_left a (Nat.mul_le_mul_right Y hj8)
           _ = 8*a*Y := by ring
           _ ≤ _ := hupper
    have hsq : Real.sqrt (N:ℝ) ≤ ((j*Y : ℕ):ℝ) := hroot.trans (by exact_mod_cast hYj)
    have hlogj : Real.log N ≤ 2*Real.log (j*Y : ℕ) := by
      have hh := Real.log_le_log hNpos (Real.sqrt_le_iff.mp hsq).2
      simpa only [Real.log_pow,Nat.cast_ofNat] using hh
    have hbase : (2:ℝ)^k ≤ Real.log (j*Y : ℕ) := by linarith
    refine ⟨hY2.trans hYj,hsize,?_⟩
    calc _ ≤ (2*Real.log (j*Y : ℕ))^k := pow_le_pow_left₀ hLN.le hlogj _
         _ = (Real.log (j*Y : ℕ))^k * (2:ℝ)^k := by rw [mul_pow,mul_comm]
         _ ≤ (Real.log (j*Y : ℕ))^k * Real.log (j*Y : ℕ) :=
           mul_le_mul_of_nonneg_left hbase (pow_nonneg (Real.log_natCast_nonneg _) _)
         _ = _ := (pow_succ ..).symm
  have hsCount (j : ↥J) : ((pullStarts a (E j)).card : ℝ) ≤ D*N/(Real.log N)^k := by
    obtain ⟨_,hprod,hden⟩ := hX j.property
    have hpR : (a:ℝ)*((j.val*Y : ℕ):ℝ) ≤ N := by exact_mod_cast hprod
    calc _ ≤ (a:ℝ)*(E j).card := by exact_mod_cast card_pullStarts a (E j)
         _ ≤ (a:ℝ)*(D*(j.val*Y : ℕ)/(Real.log (j.val*Y : ℕ))^K) :=
           mul_le_mul_of_nonneg_left (hE j) (Nat.cast_nonneg a)
         _ = D*((a:ℝ)*(j.val*Y : ℕ))/(Real.log (j.val*Y : ℕ))^K := by ring
         _ ≤ _ := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpR hD.le)
           (pow_pos hLN _) hden
  refine ⟨B,?_,?_⟩
  · have hcard : (B.card:ℝ) ≤ ∑ j ∈ J.attach, ((pullStarts a (E j)).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s:=J.attach) (t:=fun j => pullStarts a (E j)))
    calc
      _ ≤ _ := hcard
      _ ≤ ∑ _j ∈ J.attach, D*N/(Real.log N)^k := sum_le_sum (fun j _ => hsCount j)
      _ = _ := by simp [J,Nat.card_Icc]; ring
  · intro s hs hsB
    let x := (s-1)/a
    obtain ⟨j,hj,hm⟩ := cover_start ha0 hupper hlower hs
    let i : ↥J := ⟨j,hj⟩
    let X := j*Y
    obtain ⟨hX2,hprod,hden⟩ := hX hj
    have hXN : X ≤ N := (Nat.le_mul_of_pos_left X ha0).trans hprod
    obtain ⟨hz1,hzN,hzlog⟩ := hcut X hX2 hXN
    refine ⟨cutoff X,scalePrimes X,hz1,hzN,hzlog,?_,?_⟩
    · intro p hp
      exact ⟨(mem_filter.mp hp).2,(mem_range.mp (mem_filter.mp hp).1).le⟩
    · intro r
      have hspos : 0<s := by have hsl := (mem_Icc.mp hs).1; omega
      have hnot : x ∉ E i := fun he => hsB (mem_biUnion.mpr
        ⟨i,mem_attach _ _,mem_pullStarts ha0 hspos he⟩)
      let y := (s+4*width N)/a
      have hxy : x ≤ y := Nat.div_le_div_right (by omega)
      have hlen : y-x ≤ H := by
        have eq : s+4*width N = (s-1)+(4*width N+1) := by omega
        have hh := Nat.add_div_le_div_add_div_add_one (s-1) (4*width N+1) a
        apply Nat.sub_le_iff_le_add.mpr
        dsimp only [x,y,H,sourceLength]
        rw [eq]
        simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hh
      let t := y-x
      have heq : x+t=y := Nat.add_sub_of_le hxy
      have hh := hg i x hm hnot t hlen (PolynomialTransfer.ch r (a:ZMod (modulus (width N))))
        (PolynomialTransfer.cn ..)
      change ‖PolynomialTransfer.F (blockWeight a s (4*width N) ArithmeticFunction.vonMangoldt) r - _‖ ≤ _
      rw [block_error_norm ha0 hspos (by unfold modulus; omega)]
      change ‖∑ m ∈ Ioc x y, _‖ / (modulus (width N):ℝ) ≤ _
      rw [heq] at hh
      apply (div_le_iff₀ (by exact_mod_cast (Nat.succ_pos (8*width N)) : 0 < (modulus (width N):ℝ))).mpr
      calc _ ≤ (H:ℝ)/(Real.log X)^K := hh
           _ ≤ (modulus (width N):ℝ)/(Real.log N)^k :=
             div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hHM) (pow_pos hLN _) hden
           _ = _ := by ring

theorem mangoldt_of_linear (h : LinearDiscorrelation) : MangoldtApproximation := by
  apply mangoldt_of_root_linear
  intro _ K
  obtain ⟨C,hC,T,hgood⟩ := h K
  exact ⟨C,hC,T,fun X H hT hX hlo hup _ => hgood X H hT hX hlo hup⟩

noncomputable def sieveModulus (X : ℕ) : ℕ := ∏ p ∈ scalePrimes X, p

noncomputable def cramerWeight (X m : ℕ) : ℝ :=
  if m.Coprime (sieveModulus X) then (sieveModulus X : ℝ) / (sieveModulus X).totient else 0

theorem mem_scalePrimes (X p : ℕ) :
    p ∈ scalePrimes X ↔ p.Prime ∧ (p:ℝ) < Real.exp ((Real.log X)^(1/10:ℝ)) := by
  simp only [scalePrimes,cutoff,mem_filter,mem_range,Nat.lt_ceil,and_comm]

theorem model_eq_cramer (X m : ℕ) : modelWeight (scalePrimes X) m = cramerWeight X m := by
  let P := scalePrimes X
  let W := sieveModulus X
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := ((mem_scalePrimes X p).mp h).1
  have hco : m.Coprime W ↔ ∀ p ∈ P, ¬p ∣ m := by
    unfold W sieveModulus
    rw [Nat.coprime_prod_right_iff]
    exact forall₂_congr (fun p h => Nat.coprime_comm.trans (hp p h).coprime_iff_not_dvd)
  have hW : 0 < W := prod_pos fun p h => (hp p h).pos
  have hfac : W.primeFactors = P := Nat.primeFactors_prod hp
  have hφ := congrArg (fun z : ℚ => (z:ℝ)) (Nat.totient_eq_mul_prod_factors W)
  push_cast at hφ
  rw [hfac] at hφ
  have hprod : 0 < ∏ p ∈ P, (1-1/(p:ℝ)) := by
    apply prod_pos
    intro p h
    have hpos : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hpos)
  change (if ∀ p ∈ P, ¬p ∣ m then modelFactor P else 0) =
    (if m.Coprime W then (W:ℝ)/W.totient else 0)
  by_cases hm : m.Coprime W
  · rw [ite_eq_left hm,ite_eq_left (hco.mp hm)]
    unfold modelFactor
    rw [hφ]
    simp only [←one_div] at *
    field_simp [ne_of_gt (by exact_mod_cast hW : (0:ℝ)<W),hprod.ne']
  · rw [ite_eq_right hm,ite_eq_right (fun h => hm (hco.mpr h))]

private theorem count_unit_cells {A : Finset ℕ} {B : Set ℝ}
    (hB : ∀ n ∈ A, Set.Ico (n:ℝ) (n+1) ⊆ B) :
    (A.card : ENNReal) ≤ MeasureTheory.volume B := by
  let I := fun n : ℕ => Set.Ico (n:ℝ) (n+1)
  have hd : (↑A : Set ℕ).PairwiseDisjoint I := by
    intro m _ n _ hmn
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hm₁,hm₂⟩ := hx
    obtain ⟨hn₁,hn₂⟩ := hy
    rcases lt_or_gt_of_ne hmn with h | h
    · have hle : (m:ℝ)+1 ≤ n := by exact_mod_cast h
      linarith
    · have hle : (n:ℝ)+1 ≤ m := by exact_mod_cast h
      linarith
  have hm := MeasureTheory.measure_biUnion_finset (μ:=MeasureTheory.volume) hd
    (fun _ _ => measurableSet_Ico)
  have hvol (n : ℕ) : MeasureTheory.volume (I n) = 1 := by simp [I,Real.volume_Ico]
  calc _ = MeasureTheory.volume (⋃ n ∈ A, I n) := by simp only [hm,hvol,sum_const,nsmul_eq_mul,mul_one]
       _ ≤ _ := MeasureTheory.measure_mono (by
         intro x hx
         obtain ⟨n,hn,hi⟩ := Set.mem_iUnion₂.mp hx
         exact hB n hn hi)

/-- The real-start linear-phase estimate, with only initial subintervals of integer length. -/
def RealLinearDiscorrelation : Prop :=
  ∀ K : ℕ, ∃ D : ℝ, 0 < D ∧ ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → 2 ≤ X →
    (X:ℝ)^(17/36:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
    ∃ bad : Set ℝ, MeasureTheory.volume bad ≤ ENNReal.ofReal (D*X/(Real.log X)^K) ∧
      ∀ x ∈ Set.Ico (X:ℝ) (2*(X:ℝ)), x ∉ bad → ∀ t : ℕ, t ≤ H → ∀ θ : ℝ,
      ‖∑ m ∈ Ioc ⌊x⌋₊ ⌊x+(t:ℝ)⌋₊,
        ((ArithmeticFunction.vonMangoldt m - cramerWeight X m : ℝ) : ℂ) *
          Complex.exp ((m:ℂ)*((θ:ℂ)*Complex.I))‖ ≤ H/(Real.log X)^K

theorem linear_of_real_starts (hr : RealLinearDiscorrelation) : LinearDiscorrelation := by
  intro K
  obtain ⟨D,hD,T,hreal⟩ := hr K
  have hc := (isLittleO_log_rpow_rpow_atTop (K:ℝ) (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1)
  obtain ⟨U,hU⟩ := Filter.eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hc)
  refine ⟨D+1,by linarith,max T U,?_⟩
  intro X H hX hx2 hlow hupp
  obtain ⟨S,hS,hrS⟩ := hreal X H (by omega) hx2 hlow hupp
  let good := fun x : ℕ => ∀ t ≤ H, ∀ z : ℂ, ‖z‖=1 →
    ‖∑ m ∈ Ioc x (x+t), ((ArithmeticFunction.vonMangoldt m-modelWeight (scalePrimes X) m : ℝ):ℂ)*z^m‖
      ≤ H/(Real.log X)^K
  let B := (Ico X (2*X)).filter (fun x => ¬good x)
  have hcells : ∀ n ∈ B, Set.Ico (n:ℝ) (n+1) ⊆ S := by
    intro n hn y hy
    obtain ⟨hnI,hbad⟩ := mem_filter.mp hn
    obtain ⟨hnlo,hnhi⟩ := mem_Ico.mp hnI
    obtain ⟨hyl,hyu⟩ := hy
    by_contra hg
    have hyy : y ∈ Set.Ico (X:ℝ) (2*(X:ℝ)) := by
      have h₁ : (X:ℝ) ≤ n := by exact_mod_cast hnlo
      have h₂ : (n:ℝ)+1 ≤ 2*(X:ℝ) := by exact_mod_cast hnhi
      exact ⟨h₁.trans hyl,hyu.trans_le h₂⟩
    have hy0 : 0 ≤ y := (Nat.cast_nonneg _).trans hyl
    have hfl := (Nat.floor_eq_iff hy0).mpr ⟨hyl,hyu⟩
    apply hbad
    intro t ht z hz
    have hr' := hrS y hyy hg t ht z.arg
    have he : Complex.exp ((z.arg:ℂ)*Complex.I) = z := by
      simpa only [hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z
    simpa only [Nat.floor_add_natCast hy0,hfl,Complex.exp_nat_mul,he,model_eq_cramer] using hr'
  have hpos := Real.log_pos (by exact_mod_cast (by omega : 1<X) : (1:ℝ)<X)
  have hcard : (B.card:ℝ) ≤ D*X/(Real.log X)^K := by
    have hh := (count_unit_cells hcells).trans hS
    simpa only [ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity : 0≤D*X/(Real.log X)^K)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  have hscale : (Real.log X)^K ≤ (X:ℝ) := by
    simpa only [Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hpos.le _),
      abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X),one_mul] using hU X (by omega)
  refine ⟨insert (2*X) B,?_,?_⟩
  · have hi : ((insert (2*X) B).card : ℝ) ≤ B.card+1 := by exact_mod_cast card_insert_le (2*X) B
    have h1 := (one_le_div (pow_pos hpos K)).mpr hscale
    calc
      _ ≤ (D*X/(Real.log X)^K) + (X:ℝ)/(Real.log X)^K := hi.trans (add_le_add hcard h1)
      _ = _ := by ring
  · intro n hn hclean
    have hnb : n ∉ B := fun hh => hclean (mem_insert_of_mem hh)
    have hne : n ≠ 2*X := fun hh => hclean (mem_insert.mpr (Or.inl hh))
    have hi := mem_Icc.mp hn
    change good n
    by_contra hh
    exact hnb (mem_filter.mpr ⟨mem_Ico.mpr ⟨hi.1,by omega⟩,hh⟩)

/-
The zero-density, smoothing and orthogonality arguments in this section adapt
FrontierSkirtPolylogModuli and DynThinWindowExceptions to general fixed powers
of the logarithm in the conductor. These developments use the Ostmann work of
Robby Sneiderman and Matteo Cipollina and the contributions credited in those
modules. Copyright (c) 2026 Robby Sneiderman and Matteo Cipollina.
SPDX-License-Identifier: Apache-2.0
-/
namespace PolylogModuli

open Filter OAI.Ostmann V1l
open scoped Topology Classical

private theorem modulus_power {q l : ℝ} {b : ℕ} (hl : 1≤l) (hq : q≤2*l^b) : q≤(2*l)^(b+1) := by
  rw [mul_pow]
  have h2 : (2:ℝ)≤2^(b+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) (show 1≤b+1 by omega)
  exact hq.trans (mul_le_mul h2 (pow_le_pow_right₀ hl (Nat.le_succ _)) (pow_nonneg (by linarith) _) (by positivity))

private theorem log_modulus {q l : ℝ} {b : ℕ} (hq : 1≤q) (hl : 1≤l) (hcap : q≤2*l^b) :
    Real.log q ≤ ((b+1:ℕ):ℝ)*Real.log (2*l) := by
  simpa only [Real.log_pow] using Real.log_le_log (by linarith : 0<q) (modulus_power hl hcap)

private theorem small_proxy {l : ℝ} (hl : 1≤l) : 1≤2*l ∧ 2*l≤2*l^24 := by
  refine ⟨by linarith,mul_le_mul_of_nonneg_left ?_ (by norm_num)⟩
  simpa only [pow_one] using pow_le_pow_right₀ hl (by norm_num : 1≤24)

private theorem large_height_strip (A b : ℕ) :
    ∃ T : ℝ, 0<T ∧ ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ)≤2*(Real.log X)^b →
      ∀ (χ : DirichletCharacter ℂ q) (z : ℂ), T≤|z.im| → |z.im|≤X^2 → z.re<1 →
        DirichletCharacter.LFunction χ z=0 → z.re≤1-V2j A X := by
  obtain ⟨c,_,T,hc,_,hT,hstrip⟩ := OAI.Vg.V1bc
  let v : ℝ := (b+1:ℕ)
  have hv : 1≤v := by dsimp only [v]; exact_mod_cast (show 1≤b+1 by omega)
  have hvp : 0<v := by linarith
  obtain ⟨S,hbound⟩ := Vjs.V1vq A (c/v) (div_pos hc hvp)
  refine ⟨T,hT,?_⟩
  filter_upwards [eventually_ge_atTop S,eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with X hS hX hl
  intro q _ hcap χ z ht htX hre hz
  let l := Real.log X
  let H := OAI.Vg.V96 (2*z.im)
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  obtain ⟨hH,hHX⟩ := Vjs.V1w7 X z.im hX htX
  change 1≤H at hH
  change H≤4*l at hHX
  obtain ⟨hp,hpcap⟩ := small_proxy hl
  have hbase := hbound X hS (2*l) H hp hpcap hH hHX
  have hlog := log_modulus hq hl hcap
  have hden : 1+Real.log (q:ℝ)+Real.log H ≤ v*(1+Real.log (2*l)+Real.log H) := by
    have hh := le_mul_of_one_le_left (add_nonneg zero_le_one (Real.log_nonneg hH)) hv
    linarith only [hh,hlog]
  have hd : 0<1+Real.log (q:ℝ)+Real.log H := by linarith [Real.log_nonneg hq,Real.log_nonneg hH]
  have hgap : V2j A X≤c*OAI.Vg.V36 (2*z.im)/OAI.Vg.Vcw q (2*z.im) := calc
    _ ≤ _ := hbase
    _ = c*H^(-(2/3:ℝ))/(v*(1+Real.log (2*l)+Real.log H)) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hc.le (Real.rpow_nonneg (by linarith : 0≤H) _)) hd hden
  by_contra! h
  have hupper : z.re≤1+OAI.Vg.V36 (2*z.im)/16 := by
    have hpos : 0≤H^(-(2/3:ℝ)) := Real.rpow_nonneg (by linarith) _
    change z.re≤1+H^(-(2/3:ℝ))/16
    linarith
  have hn := (hstrip q χ z.im z.re ht (by linarith) hupper).1
  have he : (z.re:ℂ)+Complex.I*(z.im:ℂ)=z := by apply Complex.ext <;> simp
  exact hn (he.symm ▸ hz)

private theorem small_height_width (A b : ℕ) {T c : ℝ} (hT : 2≤T) (hc : 0<c) :
    ∀ᶠ X : ℝ in atTop, ∀ q : ℝ, 1≤q → q≤2*(Real.log X)^b → V2j A X≤c/Real.log (2*q*T) := by
  let v : ℝ := (b+1:ℕ)
  have hv : 1≤v := by dsimp only [v]; exact_mod_cast (show 1≤b+1 by omega)
  have hvp : 0<v := by linarith
  obtain ⟨S,hbound⟩ := Vvd.V1g4 A (c/v) T (div_pos hc hvp) hT
  filter_upwards [eventually_ge_atTop S,Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hX hl
  intro q hq hcap
  let l := Real.log X
  obtain ⟨hp,hpcap⟩ := small_proxy hl
  have hbase := hbound X hX (2*l) hp hpcap
  have hlog (u : ℝ) (hu : 1≤u) : Real.log (2*u*T)=Real.log (2*T)+Real.log u := by
    rw [show 2*u*T=(2*T)*u by ring,Real.log_mul (by positivity) (by linarith)]
  have hden : Real.log (2*q*T) ≤ v*Real.log (2*(2*l)*T) := by
    rw [hlog q hq,hlog (2*l) hp]
    have hh := le_mul_of_one_le_left (Real.log_nonneg (by linarith : 1≤2*T)) hv
    linarith only [hh,log_modulus hq hl hcap]
  have hpos : 0<Real.log (2*q*T) := Real.log_pos (by nlinarith [mul_le_mul_of_nonneg_right hq (by linarith : 0≤T)])
  exact hbase.trans ((by ring : c/v/Real.log (2*(2*l)*T)=c/(v*Real.log (2*(2*l)*T))).le.trans
    (div_le_div_of_nonneg_left hc.le hpos hden))

private theorem real_zero_width (A b : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ e : PrimitiveRealZero,
      (e.modulus:ℝ)≤2*(Real.log X)^b → e.beta≤1-V2j A X := by
  let v : ℝ := (b+1:ℕ)
  have hv : 0<v := by dsimp [v]; positivity
  let ε := 1/(2*v)
  have he : 0<ε := by dsimp [ε]; positivity
  obtain ⟨C,hC,hSiegel⟩ := V1uy ε he
  filter_upwards [Vhx.V1ds A (2*C) (by positivity),Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with X hproxy hl
  intro e hcap
  let l := Real.log X
  have hlp : 0<l := by change 1≤l at hl; linarith
  have hq : 0≤(e.modulus:ℝ) := Nat.cast_nonneg _
  have hε : v*ε=1/2 := by dsimp only [ε]; field_simp
  have hh : (e.modulus:ℝ)^ε ≤ 2*l^(1/2:ℝ) := calc
    _ ≤ ((2*l)^(b+1))^ε := Real.rpow_le_rpow hq (modulus_power hl hcap) he.le
    _ = (2*l)^(1/2:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),hε]
    _ = (2:ℝ)^(1/2:ℝ)*l^(1/2:ℝ) := Real.mul_rpow (by norm_num) hlp.le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ)) (by norm_num : (1/2:ℝ)≤1)
  have hstar : (l^24)^(1/48:ℝ) = l^(1/2:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul hlp.le]; norm_num
  apply hproxy (l^24) e.beta (by positivity) (by change l^24≤2*l^24; linarith [pow_nonneg hlp.le 24]) e.beta_lt_one
  rw [hstar]
  exact (hSiegel e).trans ((mul_le_mul_of_nonneg_left hh hC.le).trans_eq (by ring))

/-- Zero exclusion is uniform for every fixed power of the logarithm in the conductor bound. -/
theorem zero_width (A b : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ χ : PrimitiveComplexCharacter, (χ.modulus:ℝ)≤2*(Real.log X)^b →
      ∀ i : ℕ, |((V1 χ).zeros i).im|≤X^2 → ((V1 χ).zeros i).re≤1-V2j A X := by
  obtain ⟨T₀,_,hhigh⟩ := large_height_strip A b
  obtain ⟨c,hc,hclass⟩ := Vta.V10u
  let T := max T₀ 2
  have hT : 2≤T := le_max_right ..
  filter_upwards [hhigh,small_height_width A b hT hc,real_zero_width A b] with X h₁ h₂ h₃
  intro χ hcap i hi
  have hq : (1:ℝ)≤χ.modulus := by exact_mod_cast χ.positive
  by_cases hlow : |((V1 χ).zeros i).im|≤T
  · by_contra! hb
    have hcut := h₂ χ.modulus hq hcap
    have hnear : 1-c/Real.log (2*(χ.modulus:ℝ)*T)≤((V1 χ).zeros i).re := by linarith
    obtain ⟨e,heq,heb,_⟩ := hclass χ.modulus χ.positive T hT χ le_rfl i hlow hnear
    have h := h₃ e (by simpa only [heq] using hcap)
    rw [heb] at h
    linarith
  · let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
    exact h₁ χ.modulus hcap χ.character ((V1 χ).zeros i)
      ((le_max_left T₀ 2).trans (le_of_not_ge hlow)) hi ((V1 χ).in_strip i).2 ((V1 χ).actual_zero i)



open Finset Filter MeasureTheory OAI.Ostmann V1l V1e V6i Vct Vg1 Vx V7e V86 Vex V82 Vbt
open scoped BigOperators Interval Topology Classical

private theorem raw_zero_mean (A b : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ S : ℝ, ∀ X h : ℝ, S≤X → 0<h → h≤X → ∀ χ : PrimitiveComplexCharacter,
      (χ.modulus:ℝ)≤2*(Real.log X)^b → (χ.modulus:ℝ)^2/(h/X)≤X^(5/9:ℝ) →
      ∀ K : ℕ, Real.log ((χ.modulus:ℝ)*(2:ℝ)^(K+1))≤2*Real.log X →
      (∫ y in X..2*X, ‖∑ i∈(V1 χ).V14 ((2:ℝ)^(K+1)), Ve y h ((V1 χ).zeros i)‖^2) ≤ C*h^2*X/(Real.log X)^A := by
  obtain ⟨C,hC,S,hraw⟩ := V93.Full_Vp9 A
  obtain ⟨T,hT⟩ := eventually_atTop.mp (zero_width (A+6) b)
  refine ⟨C,hC,max 2 (max S T),?_⟩
  intro X h hX hh hupper χ hcap hscale K height
  have hx : 0<X := by have := le_of_max_le_left hX; linarith
  have hq : 1≤(χ.modulus:ℝ) := by exact_mod_cast χ.positive
  let U : ℝ := 2^(K+1)
  have hu : U≤X^2 := by
    have hprod : (χ.modulus:ℝ)*U≤X^2 := by
      apply (Real.log_le_log_iff (by dsimp [U]; positivity) (by positivity)).mp
      simpa only [Real.log_pow,Nat.cast_ofNat] using height
    exact (le_mul_of_one_le_left (by dsimp [U]; positivity) hq).trans hprod
  have hr := hraw χ.modulus χ.positive K X h (le_of_max_le_left (le_of_max_le_right hX)) hh hupper hscale height
    {χ} (by intro ξ hξ; simp only [mem_singleton.mp hξ,le_refl]) (fun ξ => (V1 ξ).V14 U) (fun _ _ => subset_refl _)
    (by
      intro ξ hξ i hi
      have heq : ξ=χ := mem_singleton.mp hξ
      subst ξ
      have him := ((V1 χ).V2r U i).mp hi
      exact hT X (le_of_max_le_right (le_of_max_le_right hX)) χ hcap i (him.trans hu))
  simpa only [sum_singleton] using hr

private theorem smooth_zero_mean (A b : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ S : ℝ, ∀ X h δ : ℝ, S≤X → 0<h → h≤X/2 → 0<δ → δ≤X/2 →
      ∀ χ : PrimitiveComplexCharacter, (χ.modulus:ℝ)≤2*(Real.log (X/2))^b →
      (χ.modulus:ℝ)^2/(h/X)≤X^(5/9:ℝ) → ∀ K : ℕ,
      Real.log ((χ.modulus:ℝ)*(2:ℝ)^(K+1))≤2*Real.log (X/2) →
      (∫ y in X..2*X, ‖V3q (fun u => ∑ i∈(V1 χ).V14 ((2:ℝ)^(K+1)), Ve u h ((V1 χ).zeros i)) δ y‖^2) ≤
        C*h^2*X/(Real.log X)^A := by
  obtain ⟨C,hC,S,hr⟩ := raw_zero_mean A b
  refine ⟨((2:ℝ)^A+1)*C,by positivity,max 4 (2*S),?_⟩
  intro X h δ hX hh hupper hd hδ χ hcap hscale K height
  have hx := le_of_max_le_left hX
  have hs := le_of_max_le_right hX
  have hlog := Real.log_le_log (by linarith : 0<X/2) (by linarith : X/2≤X)
  have hl0 := Real.log_nonneg (by linarith : 1≤X/2)
  let f := fun u => ∑ i∈(V1 χ).V14 ((2:ℝ)^(K+1)), Ve u h ((V1 χ).zeros i)
  apply ThinBoundary.average_budget f X h δ C A hx hd hδ hC.le (Vab _ _ _ _ h (by linarith) hh.le)
  · exact hr (X/2) h (by linarith) hh hupper χ hcap (ThinBoundary.scale_half (by linarith) hscale) K height
  · exact hr X h (by linarith) hh (by linarith) χ (hcap.trans (by gcongr)) hscale K (by linarith)

private theorem boundary_remainder (f : ℝ → ℂ) {E q X y h δ : ℝ}
    (hE : 0≤E) (hq : 1≤q) (hqX : q≤X) (hX : 4≤X) (hy : y∈Set.Icc X (2*X))
    (hh : 0≤h) (hhX : h≤X) (hδ : 0<δ) (hδX : δ≤X/2)
    (hf : ∀ u : ℝ, 1≤u → ‖f u‖ ≤ E*Real.sqrt u*(1+Real.log q)) :
    ‖V1c f y h δ‖ ≤ 208*E*(Real.sqrt X*Real.log X/δ) := by
  have hx : 0≤X := by linarith
  have hL := V23g X hX
  have hqlog : 1+Real.log q≤2*Real.log X := by
    linarith [Real.log_le_log (by linarith : 0<q) hqX]
  have hb (u : ℝ) (hl : X/2≤u) (hu : u≤3*X) : ‖f u‖≤52*E*Real.sqrt X*Real.log X := by
    have hroot : Real.sqrt u ≤ 2*Real.sqrt X := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by rw [mul_pow,Real.sq_sqrt hx]; linarith⟩
    calc _ ≤ E*Real.sqrt u*(1+Real.log q) := hf u (by linarith)
         _ ≤ (E*(2*Real.sqrt X))*(2*Real.log X) :=
           mul_le_mul (mul_le_mul_of_nonneg_left hroot hE) hqlog (by linarith [Real.log_nonneg hq]) (by positivity)
         _ ≤ _ := by linarith only [mul_nonneg (mul_nonneg hE (Real.sqrt_nonneg X)) (by linarith : 0≤Real.log X)]
  have h := Vun f y h δ (52*E*Real.sqrt X*Real.log X) hδ
    (hb (y+h) (by linarith [hy.1]) (by linarith [hy.2])) (hb (y+h-δ) (by linarith [hy.1]) (by linarith [hy.2]))
    (hb y (by linarith [hy.1]) (by linarith [hy.2])) (hb (y-δ) (by linarith [hy.1]) (by linarith [hy.2]))
  exact h.trans_eq (by ring)

private theorem character_boundary :
    ∃ D : ℝ, 0<D ∧ ∀ (χ : PrimitiveComplexCharacter) (X y δ U : ℝ) (h : ℕ),
      4≤X → y∈Set.Icc X (2*X) → (h:ℝ)≤X → 1≤δ → δ≤X/2 → 2≤U → (χ.modulus:ℝ)≤X →
      ‖V4q χ h y+V3q (fun u=>∑ i∈(V1 χ).V14 U, Ve u (h:ℝ) ((V1 χ).zeros i)) δ y‖ ≤
        D*(δ*Real.log X+Real.sqrt X*Real.log X/δ+(χ.modulus:ℝ)^2*X^2*Real.log ((χ.modulus:ℝ)*U)/(δ*U)) := by
  obtain ⟨E,hE,hr⟩ := Vt5
  have hconst := Vj5
  refine ⟨20+208*E+V38,by positivity,?_⟩
  intro χ X y δ U h hX hy hhX hd hdX hU hqX
  have hx : 2≤X := by linarith
  have hδ : 0<δ := by linarith
  have hq : 1≤(χ.modulus:ℝ) := by exact_mod_cast χ.positive
  have hl := Real.log_nonneg (by nlinarith : 1≤(χ.modulus:ℝ)*U)
  have hLX := Real.log_nonneg (by linarith : 1≤X)
  obtain ⟨c,hc⟩ := hr χ
  have hs := V1co χ h X y δ hx hy hhX hd hdX
  have he := boundary_remainder (V7p χ c) hE.le hq hqX hX hy (Nat.cast_nonneg h) hhX hδ hdX hc
  have ho := V1wr χ X y h δ hx hy (Nat.cast_nonneg h) hhX hd hdX
  have ht := V1t6 χ.modulus χ.positive χ le_rfl X y h δ U hx hy (Nat.cast_nonneg h) hhX hδ hdX hU
  have hid := V172 χ c y h δ U hδ (by linarith [hy.1]) (Nat.cast_nonneg h)
  have hh := V1gu (V4q χ h y) _ _ _ _ _ hid
  apply le_trans _ (Vwl E (δ*Real.log X) (Real.sqrt X*Real.log X/δ)
    ((χ.modulus:ℝ)^2*X^2*Real.log ((χ.modulus:ℝ)*U)/(δ*U)) hE (by positivity) (by positivity) (by positivity))
  linarith only [hs,he,ho,ht,hh]



open Finset Filter MeasureTheory OAI.Ostmann V1l V1e V6i Vct Vg1 Vx V7e V86 V11r
open scoped BigOperators Interval Topology Classical

private theorem half_cutoff (b : ℕ) :
    ∀ᶠ X : ℝ in atTop, (Real.log X)^b ≤ 2*(Real.log (X/2))^(b+1) := by
  filter_upwards [eventually_ge_atTop (4:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop ((2:ℝ)^b+2)]
    with X hX hL
  have hx : 0<X := by linarith
  have hp : 0≤Real.log (X/2) := Real.log_nonneg (by linarith)
  have he := Real.log_div hx.ne' (by norm_num : (2:ℝ)≠0)
  have hd : (2:ℝ)^b ≤ Real.log (X/2) := by rw [he]; linarith [Real.log_two_lt_d9]
  have hh : Real.log X ≤ 2*Real.log (X/2) := by
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2≤X/2)]
  calc
    _ ≤ (2*Real.log (X/2))^b := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hh _
    _ ≤ (Real.log (X/2))^(b+1) := by
      rw [mul_pow,pow_succ,mul_comm ((Real.log (X/2))^b)]
      exact mul_le_mul_of_nonneg_right hd (pow_nonneg hp _)
    _ ≤ _ := by linarith [pow_nonneg hp (b+1)]

private theorem primitive_mean (A b : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 0<h → (h:ℝ)≤X/2 →
      ∀ χ : PrimitiveComplexCharacter, (χ.modulus:ℝ)≤(Real.log X)^b →
      (χ.modulus:ℝ)^2*X^(4/9:ℝ)≤h →
      (∫ y in X..2*X, ‖V4q χ h y‖^2) ≤ C*(h:ℝ)^2*X/(Real.log X)^A := by
  obtain ⟨C,hC,S,hsmooth⟩ := smooth_zero_mean A (b+1)
  obtain ⟨D,hD,hboundary⟩ := character_boundary
  refine ⟨2*C+24*D^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop S,eventually_ge_atTop (4:ℝ),half_cutoff b,
    ThinBoundary.eventual_log_power b (1/2) 8 (by norm_num),
    ThinBoundary.eventual_log_power (A+2) (1/18) 16 (by norm_num)] with X hS hX hhalf hcap habs
  intro h hh hupper χ hqcap hlower
  let q : ℝ := χ.modulus
  let δ := X^(1/12:ℝ)
  let L := Real.log X
  have hx : 0<X := by linarith
  have hx1 : 1≤X := by linarith
  have hh' : 0<(h:ℝ) := by exact_mod_cast hh
  have hq : 1≤q := by dsimp only [q]; exact_mod_cast χ.positive
  have hXlog : 0≤L := Real.log_nonneg hx1
  have hδ : 1≤δ := Real.one_le_rpow hx1 (by norm_num)
  have hδpos : 0<δ := by linarith
  have hqX : q≤X := by
    have hq2 : q^2≤h := (le_mul_of_one_le_right (sq_nonneg q) (Real.one_le_rpow hx1 (by norm_num : (0:ℝ)≤4/9))).trans hlower
    nlinarith
  have hδhalf : δ≤X/2 := calc
    _ ≤ Real.sqrt X := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    _ ≤ _ := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith [mul_nonneg hx.le (by linarith : 0≤X-4)]⟩
  obtain ⟨K,hlo,hhi⟩ := exists_nat_pow_near (Real.one_le_rpow hx1 (by norm_num : (0:ℝ)≤3/2)) (by norm_num : (1:ℝ)<2)
  let U : ℝ := 2^(K+1)
  have hU : 2≤U := by dsimp [U]; rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : 1≤(2:ℝ)) (n:=K)]
  have hqsmall : 8*q≤X^(1/2:ℝ) := by linarith only [hqcap,hcap]
  have hprod : (8*q)*X^(3/2:ℝ) ≤ X^2 := calc
    _ ≤ X^(1/2:ℝ)*X^(3/2:ℝ) := mul_le_mul_of_nonneg_right hqsmall (by positivity)
    _ = _ := by rw [←Real.rpow_add hx]; norm_num
  have hUle : U≤2*X^(3/2:ℝ) := by dsimp [U]; rw [pow_succ]; linarith
  have hQU : q*U≤(X/2)^2 := by linarith only [mul_le_mul_of_nonneg_left hUle (by linarith : 0≤q),hprod]
  have height : Real.log (q*U) ≤ 2*Real.log (X/2) := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity : 0<q*U) hQU
  let M := (h:ℝ)^2*X/L^A
  let R := δ*L+Real.sqrt X*L/δ+q^2*X^2*Real.log (q*U)/(δ*U)
  let f := fun u => ∑ i∈(V1 χ).V14 U, Ve u (h:ℝ) ((V1 χ).zeros i)
  let g := V3q f δ
  have hlogU := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith : 1≤U))
  have hR : 0≤R := by dsimp only [R]; positivity
  have hM : 0≤M := by dsimp only [M]; positivity
  have hloghalf := Real.log_le_log (by linarith : 0<X/2) (by linarith : X/2≤X)
  have hres : R^2*X≤12*M := by
    have hbudget := ThinBoundary.residual_budget A hX hq hhi.le (by linarith only [height,hloghalf]) hlower habs
    change R^2*X≤M at hbudget
    linarith
  have hcont : ContinuousOn f (Set.Icc (X-δ) (2*X)) := Vab _ _ _ _ h (by linarith) hh'.le
  have hg := Vp7 f X δ hx.le hδpos.le hcont
  have hmean : (∫ y in X..2*X, ‖g y‖^2) ≤ C*M := by
    have e := hsmooth X h δ hS hh' hupper hδpos hδhalf χ (hqcap.trans hhalf)
      (ThinBoundary.scale_from_lower hx hh' hlower) K height
    exact e.trans_eq (by dsimp only [M,L]; ring)
  have hpoint (y : ℝ) (hy : y∈Set.Icc X (2*X)) : ‖V4q χ h y + g y‖ ≤ D*R :=
    hboundary χ X y δ U h hX hy (by linarith) hδ hδhalf hU hqX
  exact (V6h.Vmv (V4q χ h) g X R M C D hx.le hR hD.le hg hmean hres hpoint).trans_eq (by dsimp only [M,L]; ring)

private def classMean (A b : ℕ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ S : ℕ, ∀ X h : ℕ, S≤X → 2≤X → 0<h → (h:ℝ)≤(X:ℝ)/2 →
    (((X:ℝ)^(4/9:ℝ)≤h → (∫ y in (X:ℝ)..((2*X:ℕ):ℝ), ‖V42 h y‖^2) ≤ C*(h:ℝ)^2*X/(Real.log X)^A) ∧
      ∀ χ : PrimitiveComplexCharacter, (χ.modulus:ℝ)≤(Real.log X)^b →
          (χ.modulus:ℝ)^2*(X:ℝ)^(4/9:ℝ)≤h →
          (∫ y in (X:ℝ)..((2*X:ℕ):ℝ), ‖V4q χ h y‖^2) ≤ C*(h:ℝ)^2*X/(Real.log X)^A)

private theorem class_mean (A b : ℕ) : classMean A b := by
  obtain ⟨C,hC,S,hprincipal⟩ := ThinBoundary.characters_from_density A (Vbg.Full_Vpb A) (Vqx.Full_Vt4 A)
  obtain ⟨D,hD,hmean⟩ := primitive_mean A b
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hmean)
  refine ⟨max C D,lt_of_lt_of_le hC (le_max_left ..),max S T,?_⟩
  intro X h hXT hX hh hhX
  have hL := Real.log_natCast_nonneg X
  have inc {a d : ℝ} (had : a≤d) : a*(h:ℝ)^2*X/(Real.log X)^A ≤ d*(h:ℝ)^2*X/(Real.log X)^A := by gcongr
  refine ⟨fun hscale => ((hprincipal X h (le_of_max_le_left hXT) hX hh hhX).1 hscale).trans (inc (le_max_left ..)),?_⟩
  intro χ hq hs
  have e := hT X (le_of_max_le_right hXT) h hh hhX χ hq hs
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using e.trans (inc (le_max_right ..))



open Complex Filter Finset MeasureTheory OAI.Ostmann ArithmeticFunction Vel V7e
open V2h (V9a)
open V5d (Vaw)
open scoped Topology Interval BigOperators Classical

private theorem primitive_class_L1 (A b q:ℕ) [NeZero q] (X h:ℕ) (C:ℝ)
    (hC:0≤C) (hlog:1≤Real.log (X:ℝ))
    (hscale:(q:ℝ)^2*(X:ℝ)^(4/9:ℝ)≤(h:ℝ))
    (hsmall:(q:ℝ)≤(Real.log (X:ℝ))^b)
    (hprincipal:(∫y in (X:ℝ)..((2*X:ℕ):ℝ),‖V42 h y‖^2)≤
      C*(h:ℝ)^2*(X:ℝ)/(Real.log (X:ℝ))^(2*A))
    (hprimitive:∀χ:PrimitiveComplexCharacter,
      (χ.modulus:ℝ)≤(Real.log (X:ℝ))^b →
      (χ.modulus:ℝ)^2*(X:ℝ)^(4/9:ℝ)≤(h:ℝ) →
      (∫y in (X:ℝ)..((2*X:ℕ):ℝ),‖V4q χ h y‖^2)≤
        C*(h:ℝ)^2*(X:ℝ)/(Real.log (X:ℝ))^(2*A)) :
    (∫y in (X:ℝ)..((2*X:ℕ):ℝ),Vbj q h y)≤
      (C+1)*(q.totient:ℝ)*(h:ℝ)*(X:ℝ)/(Real.log (X:ℝ))^A := by
  have hsingle (χ:DirichletCharacter ℂ q) :
      (∫y in (X:ℝ)..((2*X:ℕ):ℝ),
        ‖V3n (V9a h y) (fun k=>(vonMangoldt k:ℂ)) χ.primitiveCharacter‖)≤
        (C+1)*(h:ℝ)*(X:ℝ)/(Real.log (X:ℝ))^A := by
    by_cases hχ : χ=1
    · subst χ
      simp_rw [V1jt]
      exact V217 (fun r=>(∑k∈Ioc r (r+h),V1n k)-(h:ℂ)) X h A C _ hC (by linarith) hprincipal
    · let p := Vni χ hχ
      have hpq : (p.modulus:ℝ)≤(q:ℝ) := by exact_mod_cast V18g χ hχ
      have hpsmall : (p.modulus:ℝ)≤(Real.log (X:ℝ))^b := hpq.trans hsmall
      have hpscale : (p.modulus:ℝ)^2*(X:ℝ)^(4/9:ℝ)≤(h:ℝ) := by
        apply le_trans _ hscale
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hpq 2) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      simp_rw [V1ju χ hχ]
      exact V217 (fun r=>∑k∈Ioc r (r+h),Vl p k) X h A C _ hC (by linarith)
        (hprimitive p hpsmall hpscale)
  have hcard : Fintype.card (DirichletCharacter ℂ q)=q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [V19x]
  apply (sum_le_sum (fun χ _=>hsingle χ)).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul,hcard]
  ring
set_option maxHeartbeats 1000000 in
theorem progression_mean (A b : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, ∀ (q : ℕ) [NeZero q] (X h : ℕ),
      X₀ ≤ X → 2 ≤ X → 0<h → (h:ℝ)≤(X:ℝ)/2 →
      (q:ℝ)^2*(X:ℝ)^(4/9:ℝ) ≤ (h:ℝ) → (q:ℝ) ≤ (Real.log (X:ℝ))^b →
      (∑ r ∈ Ico X (2*X), V3z.V6v q (Ioc r (r+h))) ≤ C*(h:ℝ)*(X:ℝ)/(Real.log (X:ℝ))^A := by
  obtain ⟨C,hC,X₀,hmean⟩ := class_mean (2*A) b
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Vw0 A 1 (by norm_num))
  obtain ⟨P,hP⟩ := eventually_atTop.1
    (V5d.Vqk A 1 (by norm_num))
  obtain ⟨M,hM⟩ := exists_nat_gt (Real.exp (1:ℝ))
  refine ⟨C+3,by positivity,X₀+N+P+M+3,?_⟩
  intro q inst X h hthreshold hX hh hhX hscale hsmall
  have hhXnat : h≤X := by exact_mod_cast (show (h:ℝ)≤(X:ℝ) by linarith)
  rw [V2h.Vdb q h (by omega : X≤2*X)]
  have hX₀ : X₀≤X := by omega
  have hNX : N≤X := by omega
  have hPX : P≤X := by omega
  have hMX : M≤X := by omega
  have hlog : 1≤Real.log (X:ℝ) := by
    have he : Real.exp (1:ℝ)≤(X:ℝ) := hM.le.trans (by exact_mod_cast hMX)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (1:ℝ)) he
  have hq1 : (1:ℝ)≤(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hx1 : (1:ℝ)≤(X:ℝ) := by exact_mod_cast (show 1≤X by omega)
  have hpow : 1≤(X:ℝ)^(4/9:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hqX : q≤X := by
    have hhR : (h:ℝ)≤(X:ℝ) := by exact_mod_cast hhXnat
    have hq2 : (q:ℝ)^2≤(h:ℝ) := (le_mul_of_one_le_right (sq_nonneg _) hpow).trans hscale
    exact_mod_cast (show (q:ℝ)≤(X:ℝ) by nlinarith)
  have hscale1 : (X:ℝ)^(4/9:ℝ)≤(h:ℝ) := by
    apply le_trans _ hscale
    exact le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (one_le_pow₀ hq1)
  have hboth := hmean X h hX₀ hX hh hhX
  have hprim := primitive_class_L1 A b q X h C hC.le hlog hscale hsmall
    (hboth.1 hscale1) hboth.2
  have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hprimdiv := div_le_div_of_nonneg_right hprim hφ.le
  have he := hN X hNX q (NeZero.pos q) hqX
  have hp := hP X hPX
  simp only [one_mul] at he hp
  have heh := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) h)
  have hph := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) h)
  calc
    _ ≤ (∫y in (X:ℝ)..((2*X:ℕ):ℝ),Vaw q h y)+
        2*(h:ℝ)*Real.sqrt ((3*X:ℕ):ℝ)*Real.log ((3*X:ℕ):ℝ) :=
      V5d.V1cz q X h (by omega) hhXnat
    _ ≤ ((∫y in (X:ℝ)..((2*X:ℕ):ℝ),Vbj q h y)/(q.totient:ℝ)+
        (h:ℝ)*(Real.log (q:ℝ)+2*Real.sqrt ((3*X:ℕ):ℝ)*Real.log ((3*X:ℕ):ℝ)))+
        2*(h:ℝ)*Real.sqrt ((3*X:ℕ):ℝ)*Real.log ((3*X:ℕ):ℝ) :=
      (add_le_add) (V17a X h (by omega) hhXnat) le_rfl
    _ ≤ (((C+1)*(q.totient:ℝ)*(h:ℝ)*(X:ℝ)/(Real.log (X:ℝ))^A)/(q.totient:ℝ)+
        (h:ℝ)*((X:ℝ)/(Real.log (X:ℝ))^A))+
        (h:ℝ)*((X:ℝ)/(Real.log (X:ℝ))^A) := by
      apply add_le_add (add_le_add hprimdiv heh)
      nlinarith only [hph]
    _ = (C+3)*(h:ℝ)*(X:ℝ)/(Real.log (X:ℝ))^A := by field_simp; ring

end PolylogModuli

section PrimeProgressions

theorem prime_class_error {q : ℕ} [NeZero q] (I : Finset ℕ) (r : ZMod q) (hr : IsUnit r) :
    |(∑ n ∈ I.filter (fun m : ℕ => (m : ZMod q) = r), primeWeight n) -
      (I.card : ℝ)/q.totient| ≤ V3z.V6v q I := by
  let S := I.filter (fun m : ℕ => (m : ZMod q) = r)
  have hp := V3z.V114 I r hr
  change ‖(∑ n ∈ S, (primeWeight n:ℂ)) - (I.card : ℂ)/(q.totient:ℂ)‖ ≤ _ at hp
  have he : (((∑ n ∈ S,primeWeight n) - (I.card : ℝ)/q.totient : ℝ) : ℂ) =
      (∑ n ∈ S, (primeWeight n:ℂ)) - (I.card : ℂ)/(q.totient:ℂ) := by push_cast; rfl
  rw [←he,Complex.norm_real,Real.norm_eq_abs] at hp
  exact hp

/-- Almost all starts satisfy the prime count simultaneously in every reduced class of q. -/
theorem prime_progression_typical (A : ℕ) (b : ℕ := 23) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ (q : ℕ) [NeZero q] (X H : ℕ),
      T ≤ X → 2 ≤ X → 0 < H → (H:ℝ) ≤ (X:ℝ)/2 →
      (q:ℝ)^2*(X:ℝ)^(4/9:ℝ) ≤ H → (q:ℝ) ≤ (Real.log X)^b →
      ∃ B : Finset ℕ, (B.card : ℝ) ≤ C*X/(Real.log X)^A ∧
        ∀ x ∈ Ico X (2*X), x ∉ B → ∀ r : ZMod q, IsUnit r →
        |(∑ n ∈ (Ioc x (x+H)).filter (fun m : ℕ => (m : ZMod q) = r), primeWeight n) -
          (H:ℝ)/q.totient| ≤ H/(Real.log X)^A := by
  obtain ⟨C,hC,T,h⟩ := PolylogModuli.progression_mean (2*A) b
  refine ⟨C,hC,T,?_⟩
  intro q _ X H hT hX hH hupper hscale hq
  let I := Ico X (2*X)
  let f := fun x => V3z.V6v q (Ioc x (x+H))
  let η := (H:ℝ)/(Real.log X)^A
  let B := I.filter fun x => η < f x
  have hl := Real.log_pos (by exact_mod_cast (by omega : 1<X) : (1:ℝ)<X)
  have hη : 0<η := div_pos (by exact_mod_cast hH) (pow_pos hl _)
  have hnn (x : ℕ) : 0 ≤ f x := (abs_nonneg _).trans (prime_class_error (Ioc x (x+H)) (1:ZMod q) isUnit_one)
  have hsum : (B.card:ℝ)*η ≤ (C*X/(Real.log X)^A)*η := by
    calc
      _ = ∑ _x ∈ B, η := by simp
      _ ≤ ∑ x ∈ B, f x := sum_le_sum (fun x hx => (mem_filter.mp hx).2.le)
      _ ≤ ∑ x ∈ I, f x := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun x _ _ => hnn x)
      _ ≤ C*H*X/(Real.log X)^(2*A) := h q X H hT hX hH hupper hscale hq
      _ = _ := by dsimp [η]; rw [show 2*A = A+A by omega,pow_add]; ring
  refine ⟨B,le_of_mul_le_mul_right hsum hη,?_⟩
  intro x hx hxB r hr
  have hv : f x ≤ η := le_of_not_gt (fun hh => hxB (mem_filter.mpr ⟨hx,hh⟩))
  simpa only [Nat.card_Ioc,Nat.add_sub_cancel_left] using (prime_class_error (Ioc x (x+H)) r hr).trans hv

end PrimeProgressions

/-- The mean-square theorem for the principal character controls the untwisted Mangoldt sum. -/
theorem typical_mangoldt_mass (A : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → 2≤X → 0<H →
      (H:ℝ) ≤ (X:ℝ)/2 → (X:ℝ)^(4/9:ℝ) ≤ H →
      ∃ B : Finset ℕ, (B.card:ℝ) ≤ C*X/(Real.log X)^A ∧
        ∀ x ∈ Ico X (2*X), x ∉ B →
        |(∑ m ∈ Ioc x (x+H), ArithmeticFunction.vonMangoldt m) - (H:ℝ)| ≤ H/(Real.log X)^A := by
  obtain ⟨C,hC,T,hmean⟩ := ThinBoundary.characters_from_density (3*A)
    (Vbg.Full_Vpb ..) (Vqx.Full_Vt4 ..)
  refine ⟨C,hC,T,?_⟩
  intro X H hT hX hH hupper hscale
  let I := Ico X (2*X)
  let err := fun x : ℕ => ‖(∑ m ∈ Ioc x (x+H), (ArithmeticFunction.vonMangoldt m : ℂ))-(H:ℂ)‖
  let η := (H:ℝ)/(Real.log X)^A
  let B := I.filter fun x => η < err x
  have hη : 0<η := div_pos (by exact_mod_cast hH)
    (pow_pos (Real.log_pos (by exact_mod_cast (by omega : 1<X))) _)
  have hraw := (hmean X H hT hX hH hupper).1 hscale
  have hsum : (∑ x ∈ I, err x ^ 2) ≤ C*(H:ℝ)^2*X/(Real.log X)^(3*A) :=
    (V2h.V8z (fun x => err x ^ 2) (by omega : X ≤ 2*X)).le.trans hraw
  have hbudget : (B.card:ℝ)*η^2 ≤ (C*X/(Real.log X)^A)*η^2 := by
    calc _ = ∑ _x ∈ B, η^2 := by simp
         _ ≤ ∑ x ∈ B, err x ^ 2 :=
           sum_le_sum (fun x hx => pow_le_pow_left₀ hη.le (mem_filter.mp hx).2.le 2)
         _ ≤ ∑ x ∈ I, err x ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun x _ _ => sq_nonneg _)
         _ ≤ _ := hsum.trans_eq (by
           dsimp [η]
           rw [show 3*A = A+A+A by omega,pow_add,pow_add]
           simp only [div_eq_mul_inv,mul_inv_rev]
           ring)
  refine ⟨B,le_of_mul_le_mul_right hbudget (sq_pos_of_pos hη),?_⟩
  intro x hx hclean
  have hle : err x ≤ η := le_of_not_gt (fun hh => hclean (mem_filter.mpr ⟨hx,hh⟩))
  have he : (((∑ m ∈ Ioc x (x+H), ArithmeticFunction.vonMangoldt m)-(H:ℝ):ℝ):ℂ) =
      (∑ m ∈ Ioc x (x+H), (ArithmeticFunction.vonMangoldt m : ℂ))-(H:ℂ) := by push_cast; rfl
  change ‖_‖ ≤ η at hle
  rw [←he,Complex.norm_real,Real.norm_eq_abs] at hle
  exact hle

theorem constant_frequency_full (A : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → 2≤X →
      (X:ℝ)^(4/9:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
      ∃ B : Finset ℕ, (B.card:ℝ) ≤ C*X/(Real.log X)^A ∧
        ∀ x ∈ Ico X (2*X), x ∉ B →
        |∑ m ∈ Ioc x (x+H), (ArithmeticFunction.vonMangoldt m-cramerWeight X m)| ≤ H/(Real.log X)^A := by
  let K := A+1
  obtain ⟨C,hC,T,hΛ⟩ := typical_mangoldt_mass K
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hw := Real.tendsto_log_atTop.comp hn
  have herr := (model_mass_error K).and (cutoff_bounds.and
    ((hw.eventually_ge_atTop 2).and (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp hn).eventually_ge_atTop 2)))
  obtain ⟨U,hU⟩ := Filter.eventually_atTop.mp herr
  refine ⟨C,hC,max T U,?_⟩
  intro X H hT hX hmin hmax
  obtain ⟨hm,hcut,hlog,hpow⟩ := hU X (le_of_max_le_right hT)
  change 2 ≤ Real.log X at hlog
  change 2 ≤ (X:ℝ)^(1/4:ℝ) at hpow
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1≤X)
  have hpos : (0:ℝ)<X := by linarith
  have hlogpos : 0 < Real.log X := by linarith
  have hHp : 0<H := by
    have h := (Real.one_le_rpow h1 (by norm_num : (0:ℝ)≤4/9)).trans hmin
    exact_mod_cast (by linarith : (0:ℝ)<H)
  have hlower := hmin
  have hupper : (H:ℝ) ≤ (X:ℝ)/2 := by
    have hh := mul_le_mul hpow hmax (Nat.cast_nonneg H) (Real.rpow_nonneg hpos.le _)
    rw [← Real.rpow_add hpos,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one] at hh
    linarith
  obtain ⟨B,hB,hgood⟩ := hΛ X H (le_of_max_le_left hT) hX hHp hupper hlower
  have hpowL : (Real.log X)^A ≤ (Real.log X)^K := pow_le_pow_right₀ (by linarith) (Nat.le_succ A)
  refine ⟨B,hB.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hlogpos _) hpowL),?_⟩
  intro x hx hclean
  have hp := hgood x hx hclean
  obtain ⟨hz,hzX,hzlog⟩ := hcut X hX le_rfl
  have hmod := hm (scalePrimes X) (cutoff X) x H (fun p h => (mem_filter.mp h).2)
    (fun p h => (mem_range.mp (mem_filter.mp h).1).le) hz hzX hzlog
    ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/3:ℝ)≤4/9)).trans hmin)
  simp_rw [model_eq_cramer] at hmod
  have hdouble : H/(Real.log X)^K + H/(Real.log X)^K ≤ (H:ℝ)/(Real.log X)^A := by
    rw [show K=A+1 from rfl,pow_succ]
    calc _ = ((H:ℝ)/(Real.log X)^A)*(2/Real.log X) := by ring
         _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hlogpos).mpr hlog)
  rw [sum_sub_distrib]
  apply le_trans _ hdouble
  exact (abs_sub_le _ (H:ℝ) _).trans (add_le_add hp (by simpa only [abs_sub_comm (H:ℝ)] using hmod))

private theorem point_error :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ m : ℕ, m ≤ 3*X →
    |ArithmeticFunction.vonMangoldt m-cramerWeight X m| ≤ 3*(Real.log X)^3 := by
  filter_upwards [modelWeight_upper,cutoff_bounds,Filter.eventually_ge_atTop (3:ℕ)]
    with X hweight hcut hX
  have hlog : 1 ≤ Real.log X := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hX : (3:ℝ) ≤ X)
    linarith [Real.log_three_gt_d9]
  have hpos : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  intro m hm
  have hlogm : Real.log m ≤ 2*Real.log X := by
    rcases Nat.eq_zero_or_pos m with he | hp
    · simp [he]; linarith
    have hh := Real.log_le_log (by exact_mod_cast hp : (0:ℝ) < m) (by exact_mod_cast hm : (m:ℝ) ≤ 3*X)
    rw [Real.log_mul (by norm_num) hpos.ne'] at hh
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hX : (3:ℝ) ≤ X)]
  obtain ⟨_,hz,_⟩ := hcut X (by omega) le_rfl
  have hP (p : ℕ) (hp : p ∈ scalePrimes X) := ((mem_scalePrimes X p).mp hp).1
  have hu := hweight (scalePrimes X) hP (fun p hp => (mem_range.mp (mem_filter.mp hp).1).le.trans hz) m
  have hn := modelWeight_nonneg (scalePrimes X) hP m
  have hpow : Real.log X ≤ (Real.log X)^3 := by simpa using pow_le_pow_right₀ hlog (by norm_num : 1≤3)
  rw [← model_eq_cramer,abs_le]
  constructor <;> linarith [ArithmeticFunction.vonMangoldt_nonneg (n:=m),ArithmeticFunction.vonMangoldt_le_log (n:=m)]

noncomputable def twistedError (X x t : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ Ioc x (x+t), ((ArithmeticFunction.vonMangoldt m-cramerWeight X m : ℝ):ℂ)*z^m

private noncomputable def meshCount (X A : ℕ) : ℕ := ⌈12*(Real.log X)^(A+3)⌉₊

private theorem mesh_geometry (A : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ, (X:ℝ)^(17/36:ℝ) ≤ H →
      let g := meshCount X A
      let d := H/g
      0<d ∧ (X:ℝ)^(11/24:ℝ) ≤ d ∧ H/d ≤ 2*g ∧
      (g:ℝ) ≤ 13*(Real.log X)^(A+3) ∧ (d:ℝ)*(3*(Real.log X)^3) ≤ H/(4*(Real.log X)^A) := by
  have h := (isLittleO_log_rpow_rpow_atTop (↑(A+3 : ℕ):ℝ) (by norm_num : (0:ℝ)<1/72)).bound
    (by norm_num : (0:ℝ)<1/26)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h, Filter.eventually_ge_atTop (3:ℕ)]
    with X hsmall hX
  let l := Real.log (X:ℝ)
  have hX1 : (1:ℝ)≤X := by exact_mod_cast (by omega : 1≤X)
  have hXp : 0<(X:ℝ) := by linarith
  have hl : 1≤l := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hX : (3:ℝ) ≤ X)
    dsimp only [l]
    linarith [Real.log_three_gt_d9]
  have hpow : l^(A+3) ≤ (1/26:ℝ)*(X:ℝ)^(1/72:ℝ) := by
    simpa only [l,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),
      abs_of_nonneg (Real.rpow_nonneg hXp.le _)] using hsmall
  let g := meshCount X A
  have hlp : 0 < l := by linarith
  have hg : 0<g := Nat.ceil_pos.mpr (show 0 < 12*l^(A+3) by positivity)
  have hlo : 12*l^(A+3) ≤ (g:ℝ) := Nat.le_ceil _
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ 12*l^(A+3) by positivity)
  change (g:ℝ) < _ at hhi
  have hbig : (g:ℝ) ≤ 13*l^(A+3) := by linarith [one_le_pow₀ hl (n:=A+3)]
  have h2g : 2*(g:ℝ) ≤ (X:ℝ)^(1/72:ℝ) := by linarith
  intro H hH
  let d := H/g
  have hscale : (2*(g:ℝ))*(X:ℝ)^(11/24:ℝ) ≤ (H:ℝ) := by
    calc _ ≤ (X:ℝ)^(1/72:ℝ)*(X:ℝ)^(11/24:ℝ) :=
           mul_le_mul_of_nonneg_right h2g (Real.rpow_nonneg hXp.le _)
         _ = (X:ℝ)^(17/36:ℝ) := by rw [← Real.rpow_add hXp]; norm_num
         _ ≤ _ := hH
  have hGmin : 2*g ≤ H := by
    have hunit := Real.one_le_rpow hX1 (by norm_num : (0:ℝ)≤11/24)
    have hh := mul_le_mul_of_nonneg_left hunit (show 0 ≤ 2*(g:ℝ) by positivity)
    exact_mod_cast (by linarith : 2*(g:ℝ) ≤ H)
  have hd : 0<d := (Nat.le_div_iff_mul_le hg).mpr (by omega)
  have hle : H ≤ 2*g*d := by
    have hh := Nat.lt_mul_div_succ H hg
    change H < g*(d+1) at hh
    rw [Nat.mul_add,Nat.mul_one] at hh
    nlinarith [Nat.le_mul_of_pos_right g hd]
  have hleR : (H:ℝ) ≤ 2*(g:ℝ)*d := by exact_mod_cast hle
  refine ⟨hd,le_of_mul_le_mul_left (hscale.trans hleR) (by positivity),?_,hbig,?_⟩
  · change H/d ≤ 2*g
    apply (Nat.div_le_iff_le_mul hd).mpr
    exact hle.trans (by omega)
  · have hsize : (g:ℝ)*d ≤ H := by exact_mod_cast Nat.mul_div_le H g
    have hc := (mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg d)).trans hsize
    apply (le_div_iff₀ (by positivity : (0:ℝ)<4*l^A)).mpr
    rw [pow_add] at hc
    linarith

/-- A logarithmic mesh converts a full-window estimate for unit phases into a common bound for all shorter truncations. -/
private theorem maximal_family (allowed : ℕ → ℂ → Prop)
    (hfullWindow : ∀ E : ℕ, ∃ D : ℝ, 0<D ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → 2≤X →
      (X:ℝ)^(11/24:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
      ∃ B : Finset ℕ, (B.card:ℝ) ≤ D*X/(Real.log X)^E ∧
        ∀ x ∈ Ico X (2*X), x ∉ B → ∀ z : ℂ, ‖z‖=1 → allowed X z →
          ‖twistedError X x H z‖ ≤ H/(Real.log X)^E) (A : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → 2≤X →
      (X:ℝ)^(17/36:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
      ∃ B : Finset ℕ, (B.card:ℝ) ≤ C*X/(Real.log X)^A ∧
        ∀ x ∈ Ico X (2*X), x ∉ B → ∀ t ≤ H, ∀ z : ℂ, ‖z‖=1 → allowed X z →
          ‖twistedError X x t z‖ ≤ H/(Real.log X)^A := by
  let K := A+(A+3)
  obtain ⟨D,hD,T,hfull⟩ := hfullWindow K
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨U,hU⟩ := Filter.eventually_atTop.mp ((mesh_geometry A).and
    (point_error.and (ht.eventually_ge_atTop 2)))
  refine ⟨26*D,by positivity,max T U,?_⟩
  intro X H hT hX hlow hhigh
  let l := Real.log (X:ℝ)
  let g := meshCount X A
  let d := H/g
  obtain ⟨hmesh,hpoint,hl⟩ := hU X (le_of_max_le_right hT)
  change 2 ≤ l at hl
  have hlp : 0<l := by linarith
  obtain ⟨hd,hmin,hnum,hg,hrem⟩ := hmesh H hlow
  let J := Icc 1 (H/d)
  have hblock (j : ↥J) : ((j.val*d : ℕ):ℝ) ≤ H := by
    have bound := (Nat.mul_le_mul_right d (mem_Icc.mp j.property).2).trans (Nat.div_mul_le_self H d)
    exact_mod_cast bound
  have hdata (j : ↥J) := hfull X (j.val*d) (le_of_max_le_left hT) hX
    (hmin.trans (by exact_mod_cast Nat.le_mul_of_pos_left d (mem_Icc.mp j.property).1))
    ((hblock j).trans hhigh)
  choose E hE hgood using hdata
  let B := J.attach.biUnion E
  refine ⟨B,?_,?_⟩
  · have hj : ((J.attach.card : ℕ):ℝ) ≤ 26*l^(A+3) := by
      have hn : J.attach.card ≤ 2*g := by simpa [J] using hnum
      have hnR : (J.attach.card:ℝ) ≤ 2*(g:ℝ) := by exact_mod_cast hn
      change (g:ℝ) ≤ 13*l^(A+3) at hg
      linarith
    have hcard : (B.card:ℝ) ≤ ∑ j ∈ J.attach, ((E j).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s:=J.attach) (t:=E))
    calc _ ≤ _ := hcard
         _ ≤ ∑ _j ∈ J.attach, D*X/l^K := sum_le_sum fun j _ => hE j
         _ = (J.attach.card:ℝ)*(D*X/l^K) := by simp
         _ ≤ (26*l^(A+3))*(D*X/l^K) := mul_le_mul_of_nonneg_right hj (by positivity)
         _ = _ := by change _ = (26*D)*X/l^A; dsimp only [K]; rw [pow_add]; field_simp; ring
  · intro x hx hxB t ht z hz hallow
    let f := fun m : ℕ => ((ArithmeticFunction.vonMangoldt m-cramerWeight X m : ℝ):ℂ)*z^m
    let j := t/d
    have hj : j*d ≤ t := Nat.div_mul_le_self t d
    have htail : t-j*d ≤ d := by
      have hh := Nat.lt_mul_div_succ t hd
      change t < d*(j+1) at hh
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm d j] at hh
      omega
    have htop : H≤X := by
      have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1≤X)
      have hh : (X:ℝ)^(3/4:ℝ) ≤ X := by
        simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (3/4:ℝ)≤1)
      exact_mod_cast hhigh.trans hh
    have hfirst : ‖∑ m ∈ Ioc x (x+j*d), f m‖ ≤ H/(2*l^A) := by
      by_cases hj0 : j=0
      · simp [hj0]; positivity
      let i : ↥J := ⟨j,mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0,Nat.div_le_div_right ht⟩⟩
      have hxE : x ∉ E i := fun he => hxB (mem_biUnion.mpr ⟨i,mem_attach _ _,he⟩)
      have hg := hgood i x hx hxE z hz hallow
      have hG : 2 ≤ l^(A+3) := by
        have hle := pow_le_pow_right₀ (by linarith : 1≤l) (by omega : 1≤A+3)
        simp only [pow_one] at hle
        linarith
      have hden : 2*l^A ≤ l^K := by rw [show K=A+(A+3) from rfl,pow_add,mul_comm (l^A)]; gcongr
      exact hg.trans (div_le_div₀ (Nat.cast_nonneg H) (by exact_mod_cast hj.trans ht) (by positivity) hden)
    have hrest : ‖∑ m ∈ Ioc (x+j*d) (x+t), f m‖ ≤ H/(4*l^A) := by
      apply (norm_sum_le ..).trans
      have hbound (m : ℕ) (hm : m ∈ Ioc (x+j*d) (x+t)) : ‖f m‖ ≤ 3*l^3 := by
        simpa only [f,norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs] using
          hpoint m (by have := (mem_Ioc.mp hm).2; have := (mem_Ico.mp hx).2; omega)
      calc _ ≤ ∑ _m ∈ Ioc (x+j*d) (x+t), 3*l^3 := sum_le_sum hbound
           _ = (((Ioc (x+j*d) (x+t)).card : ℕ):ℝ)*(3*l^3) := by simp
           _ ≤ (d:ℝ)*(3*l^3) := mul_le_mul_of_nonneg_right
             (by exact_mod_cast (by rw [Nat.card_Ioc]; omega : (Ioc (x+j*d) (x+t)).card ≤ d)) (by positivity)
           _ ≤ _ := hrem
    change ‖∑ m ∈ Ioc x (x+t), f m‖ ≤ (H:ℝ)/l^A
    rw [←sum_Ioc_consecutive f (Nat.le_add_right ..) (by omega : x+j*d ≤ x+t)]
    apply (norm_add_le ..).trans
    have hquarter : (H:ℝ)/(4*l^A) ≤ H/(2*l^A) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg H) (by positivity) (by nlinarith [pow_nonneg hlp.le A])
    calc _ ≤ H/(2*l^A) + H/(2*l^A) := add_le_add hfirst (hrest.trans hquarter)
         _ = _ := by ring

/-- Zero frequency with one exceptional set for all initial subintervals. -/
theorem constant_frequency_maximal (A : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → 2≤X →
      (X:ℝ)^(17/36:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
      ∃ B : Finset ℕ, (B.card:ℝ) ≤ C*X/(Real.log X)^A ∧
        ∀ x ∈ Ico X (2*X), x ∉ B → ∀ t ≤ H,
        |∑ m ∈ Ioc x (x+t), (ArithmeticFunction.vonMangoldt m-cramerWeight X m)| ≤ H/(Real.log X)^A := by
  have hf (K : ℕ) := constant_frequency_full K
  have hinput : ∀ E : ℕ, ∃ D : ℝ, 0<D ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → 2≤X →
      (X:ℝ)^(11/24:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
      ∃ B : Finset ℕ, (B.card:ℝ) ≤ D*X/(Real.log X)^E ∧
        ∀ x ∈ Ico X (2*X), x ∉ B → ∀ z : ℂ, ‖z‖=1 → z=1 →
          ‖twistedError X x H z‖ ≤ H/(Real.log X)^E := by
    intro E
    obtain ⟨D,hD,T,h⟩ := hf E
    refine ⟨D,hD,T,?_⟩
    intro X H hT hX hlow hhigh
    have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1≤X)
    obtain ⟨B,hB,hgood⟩ := h X H hT hX
      ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (4/9:ℝ)≤11/24)).trans hlow) hhigh
    refine ⟨B,hB,?_⟩
    intro x hx hclean _ _ rfl
    simpa only [twistedError,one_pow,mul_one,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
      using hgood x hx hclean
  obtain ⟨C,hC,T,h⟩ := maximal_family (fun _ z => z=1) hinput A
  refine ⟨C,hC,T,?_⟩
  intro X H hT hX hmin hmax
  obtain ⟨B,hB,hgood⟩ := h X H hT hX hmin hmax
  refine ⟨B,hB,?_⟩
  intro x hx hclean t ht
  simpa only [twistedError,one_pow,mul_one,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
    using hgood x hx hclean t ht 1 norm_one rfl

private theorem weighted_window_identity (f g : ℕ → ℂ) (x t : ℕ) :
    ∑ m ∈ Ioc x (x+t), f m*g m =
      (∑ m ∈ Ioc x (x+t), f m)*g (x+t) +
      ∑ j ∈ range t, (∑ m ∈ Ioc x (x+j), f m)*(g (x+j)-g (x+j+1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ, sum_Ioc_succ_top (Nat.le_add_right x t), ih,
      sum_Ioc_succ_top (Nat.le_add_right x t), sum_range_succ]
    simp only [Nat.succ_eq_add_one]
    ring

private theorem window_variation_bound (f g : ℕ→ℂ) {x t : ℕ} {B V : ℝ} (hB : 0≤B)
    (hs : ∀ j≤t, ‖∑ m ∈ Ioc x (x+j), f m‖≤B) (hg : ‖g (x+t)‖=1)
    (hv : ∀ j<t, ‖g (x+j)-g (x+j+1)‖≤V) :
    ‖∑ m ∈ Ioc x (x+t), f m*g m‖ ≤ B*(1+(t:ℝ)*V) := by
  rw [weighted_window_identity]
  have h₁ : ‖(∑ m ∈ Ioc x (x+t), f m)*g (x+t)‖≤B := by simpa only [norm_mul,hg,mul_one] using hs t le_rfl
  have h₂ : ‖∑ j∈range t, (∑ m∈Ioc x (x+j),f m)*(g (x+j)-g (x+j+1))‖ ≤ (t:ℝ)*(B*V) := by
    apply (norm_sum_le ..).trans
    calc _ ≤ ∑ _j∈range t,B*V := by
            apply sum_le_sum
            intro j hj
            rw [norm_mul]
            exact mul_le_mul (hs j (mem_range.mp hj).le) (hv j (mem_range.mp hj)) (norm_nonneg _) hB
         _ = _ := by simp
  exact (norm_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem controlled_complex_twist (f : ℕ → ℂ) {x t : ℕ} {B : ℝ}
    (hs : ∀ j≤t, ‖∑ m ∈ Ioc x (x+j), f m‖ ≤ B) (z : ℂ) (hz : ‖z‖=1) :
    ‖∑ m ∈ Ioc x (x+t), f m*z^m‖ ≤ B*(1+(t:ℝ)*‖1-z‖) := by
  have hn (j : ℕ) : ‖z^(x+j)-z^(x+j+1)‖ = ‖1-z‖ := by
    have he : z^(x+j)-z^(x+j+1) = z^(x+j)*(1-z) := by rw [pow_succ]; ring
    rw [he,norm_mul,norm_pow,hz,one_pow,one_mul]
  exact window_variation_bound f (fun m => z^m) ((norm_nonneg _).trans (hs 0 (Nat.zero_le _))) hs
    (by rw [norm_pow,hz,one_pow]) (fun j _ => (hn j).le)

theorem controlled_twist (f : ℕ → ℝ) {x t : ℕ} {B : ℝ}
    (h : ∀ j≤t, |∑ m ∈ Ioc x (x+j), f m| ≤ B) (z : ℂ) (hz : ‖z‖=1) :
    ‖∑ m ∈ Ioc x (x+t), (f m:ℂ)*z^m‖ ≤ B*(1+(t:ℝ)*‖1-z‖) := by
  exact controlled_complex_twist (fun m => (f m:ℂ)) (fun j hj => by
    simpa only [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using h j hj) z hz

/-- All phases within an arbitrary fixed log power divided by the window length of frequency zero. -/
theorem small_frequency (A J : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → 2≤X →
      (X:ℝ)^(17/36:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
      ∃ B : Finset ℕ, (B.card:ℝ) ≤ C*X/(Real.log X)^A ∧
        ∀ x ∈ Ico X (2*X), x ∉ B → ∀ t ≤ H, ∀ z : ℂ, ‖z‖=1 →
        (H:ℝ)*‖1-z‖ ≤ (Real.log X)^J →
        ‖∑ m ∈ Ioc x (x+t), ((ArithmeticFunction.vonMangoldt m-cramerWeight X m : ℝ):ℂ)*z^m‖
          ≤ H/(Real.log X)^A := by
  let K := A+J+1
  obtain ⟨C,hC,T,h0⟩ := constant_frequency_maximal K
  have htime := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨T₁,hT₁⟩ := Filter.eventually_atTop.mp (htime.eventually_ge_atTop 2)
  refine ⟨C,hC,max T T₁,?_⟩
  intro X H hT hX hmin hmax
  let l := Real.log (X:ℝ)
  have hl : 2 ≤ l := hT₁ X (le_of_max_le_right hT)
  have hlp : 0<l := by linarith
  obtain ⟨B,hB,hgood⟩ := h0 X H (le_of_max_le_left hT) hX hmin hmax
  have hk : l^A ≤ l^K := pow_le_pow_right₀ (by linarith) (by dsimp [K]; omega)
  refine ⟨B,hB.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hlp _) hk),?_⟩
  intro x hx hclean t ht z hz hθ
  have hb := controlled_twist (fun m => ArithmeticFunction.vonMangoldt m - cramerWeight X m)
    (x:=x) (t:=t) (B:=(H:ℝ)/l^K) (fun j hj => hgood x hx hclean j (hj.trans ht)) z hz
  have hfrac : 1 + (t:ℝ)*‖1-z‖ ≤ l^(J+1) := by
    have hm := (mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (t:ℝ) ≤ H) (norm_nonneg (1-z))).trans hθ
    have hJ : 1 ≤ l^J := one_le_pow₀ (by linarith)
    have hh := mul_le_mul_of_nonneg_left hl (pow_nonneg hlp.le J)
    rw [pow_succ]
    linarith
  calc
    _ ≤ _ := hb
    _ ≤ ((H:ℝ)/l^K)*l^(J+1) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = _ := by
      change _ = (H:ℝ)/l^A
      rw [show K=A+(J+1) by dsimp [K]; omega,pow_add]
      field_simp

private theorem even_mangoldt {m : ℕ} (he : Even m) (hm : ArithmeticFunction.vonMangoldt m ≠ 0) :
    ∃ i : ℕ, 0 < i ∧ m=2^i ∧ ArithmeticFunction.vonMangoldt m=Real.log 2 := by
  obtain ⟨p,i,hp,hi,heq⟩ := (isPrimePow_nat_iff m).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hm)
  have h2 : 2 ∣ p^i := heq ▸ (even_iff_two_dvd.mp he)
  have hp2 : 2=p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h2)
  subst p
  refine ⟨i,hi,heq.symm,?_⟩
  rw [←heq,ArithmeticFunction.vonMangoldt_apply_pow hi.ne',ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  norm_num

private theorem even_mass_support (x t : ℕ) (ht : t ≤ x) :
    ((Ioc x (x+t)).filter (fun m => Even m ∧ ArithmeticFunction.vonMangoldt m ≠ 0)).card ≤ 1 := by
  apply card_le_one.mpr
  intro m hm n hn
  obtain ⟨hmi,hme,hmΛ⟩ := mem_filter.mp hm
  obtain ⟨hni,hne,hnΛ⟩ := mem_filter.mp hn
  obtain ⟨i,_,hi,_⟩ := even_mangoldt hme hmΛ
  obtain ⟨j,_,hj,_⟩ := even_mangoldt hne hnΛ
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hmi
  obtain ⟨hl',hu'⟩ := mem_Ioc.mp hni
  have hdouble {v w : ℕ} (hvw : v<w) : 2*2^v ≤ 2^w := by
    simpa [pow_succ,Nat.mul_comm] using Nat.pow_le_pow_right (by norm_num : 0<2) (Nat.succ_le_of_lt hvw)
  rcases lt_trichotomy i j with h | h | h
  · have hh := hdouble h
    omega
  · rw [hi,hj,h]
  · have hh := hdouble h
    omega

private theorem reflected_phase (X x t : ℕ) (hX : 3 ≤ X) (ht : t ≤ x) (z : ℂ) (hz : ‖z‖=1) :
    ‖twistedError X x t z + twistedError X x t (-z)‖ ≤ 2*Real.log 2 := by
  let I := Ioc x (x+t)
  let B := I.filter (fun m => Even m ∧ ArithmeticFunction.vonMangoldt m ≠ 0)
  have hl : 1 ≤ Real.log X := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hX : (3:ℝ)≤X)
    linarith [Real.log_three_gt_d9]
  have hp2 : 2 ∈ scalePrimes X := (mem_scalePrimes X 2).mpr ⟨Nat.prime_two,by
    push_cast
    exact Real.exp_one_gt_two.trans_le (Real.exp_le_exp.mpr (Real.one_le_rpow hl (by norm_num)))⟩
  have hvanish {m : ℕ} (he : Even m) : cramerWeight X m = 0 := by
    rw [← model_eq_cramer, modelWeight, ite_eq_right (fun h => h 2 hp2 (even_iff_two_dvd.mp he))]
  let e := fun m : ℕ => ((ArithmeticFunction.vonMangoldt m-cramerWeight X m : ℝ):ℂ)
  have hsum : twistedError X x t z + twistedError X x t (-z) = ∑ m ∈ B, 2*(ArithmeticFunction.vonMangoldt m:ℂ)*z^m := by
    unfold twistedError
    rw [←sum_add_distrib]
    change (∑ m ∈ I, (e m*z^m+e m*(-z)^m)) = _
    calc
      _ = ∑ m ∈ I, if Even m ∧ ArithmeticFunction.vonMangoldt m ≠ 0 then
        2*(ArithmeticFunction.vonMangoldt m:ℂ)*z^m else 0 := by
        apply sum_congr rfl
        intro m _
        by_cases he : Even m
        · rw [he.neg_pow,show e m = (ArithmeticFunction.vonMangoldt m:ℂ) by simp [e,hvanish he]]
          by_cases hm : ArithmeticFunction.vonMangoldt m = 0
          · simp [hm]
          · rw [ite_eq_left ⟨he,hm⟩]; ring
        · rw [(Nat.not_even_iff_odd.mp he).neg_pow,ite_eq_right (fun h => he h.1)]; ring
      _ = _ := (sum_filter ..).symm
  rw [hsum]
  apply (norm_sum_le ..).trans
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
  calc
    _ ≤ ∑ _m ∈ B, 2*Real.log 2 := by
      apply sum_le_sum
      intro m hm
      obtain ⟨he,hnz⟩ := (mem_filter.mp hm).2
      obtain ⟨_,_,_,hΛ⟩ := even_mangoldt he hnz
      rw [norm_mul,norm_mul,norm_pow,hz,one_pow,mul_one,hΛ,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg hlog]
      norm_num
    _ = (B.card:ℝ)*(2*Real.log 2) := by simp
    _ ≤ _ := by
      apply mul_le_of_le_one_left (by positivity)
      exact_mod_cast even_mass_support x t ht

/-- Neighborhoods of the integers and half-integers, uniform in the frequency and the end point. -/
theorem integer_and_half_arcs (A J : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → 2≤X →
      (X:ℝ)^(17/36:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
      ∃ B : Finset ℕ, (B.card:ℝ) ≤ C*X/(Real.log X)^A ∧
        ∀ x ∈ Ico X (2*X), x ∉ B → ∀ t ≤ H, ∀ z : ℂ, ‖z‖=1 →
        ((H:ℝ)*‖1-z‖ ≤ (Real.log X)^J ∨ (H:ℝ)*‖1+z‖ ≤ (Real.log X)^J) →
        ‖twistedError X x t z‖ ≤ H/(Real.log X)^A := by
  obtain ⟨C,hC,T,hs⟩ := small_frequency (A+1) J
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hp := (isLittleO_log_rpow_rpow_atTop (A:ℝ) (by norm_num : (0:ℝ)<17/36)).bound
    (by norm_num : (0:ℝ)<1/4)
  obtain ⟨U,hU⟩ := Filter.eventually_atTop.mp ((ht.eventually_ge_atTop 2).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hp))
  refine ⟨C,hC,max 3 (max T U),?_⟩
  intro X H hT hX hlower hupper
  obtain ⟨hl,hpow⟩ := hU X (by omega)
  let l := Real.log (X:ℝ)
  change 2 ≤ l at hl
  have hlp : 0<l := by linarith
  have hx1 : (1:ℝ)≤X := by exact_mod_cast (by omega : 1≤X)
  have hlen : H ≤ X := by
    have hh : (X:ℝ)^(3/4:ℝ) ≤ (X:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3/4:ℝ)≤1)
    exact_mod_cast hupper.trans hh
  obtain ⟨B,hB,h⟩ := hs X H (by omega) hX hlower hupper
  have hden : l^A ≤ l^(A+1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ A)
  refine ⟨B,hB.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hlp _) hden),?_⟩
  intro x hx hclean t htle z hz hgap
  have hsmall (w : ℂ) (hw : ‖w‖=1) (hnear : (H:ℝ)*‖1-w‖ ≤ l^J) :
      ‖twistedError X x t w‖ ≤ H/(2*l^A) := by
    have hden' : 2*l^A ≤ l^(A+1) := by rw [pow_succ,mul_comm]; gcongr
    exact (h x hx hclean t htle w hw hnear).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg H) (by positivity) hden')
  rcases hgap with hg | hg
  · exact (hsmall z hz hg).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg H) (pow_pos hlp _)
      (by nlinarith [pow_nonneg hlp.le A]))
  · have hmir := reflected_phase X x t (by omega) (htle.trans (hlen.trans (mem_Ico.mp hx).1)) z hz
    have hn := hsmall (-z) (by simpa using hz) (by simpa using hg)
    have haux : l^A ≤ (1/4:ℝ)*(X:ℝ)^(17/36:ℝ) := by
      simpa only [l,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)] using hpow
    have hcancel : 2*Real.log 2 ≤ (H:ℝ)/(2*l^A) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have hmul := mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1)
        (pow_nonneg hlp.le A)
      linarith
    calc
      _ = ‖(twistedError X x t z+twistedError X x t (-z))-twistedError X x t (-z)‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
      _ ≤ H/(2*l^A)+H/(2*l^A) := add_le_add (hmir.trans hcancel) hn
      _ = _ := by ring

namespace RationalArcs

private def progression (q r : ℕ) : AffinePair := ⟨0,q,r,1⟩

private theorem progression_hit (q r p j : ℕ) :
    (progression q r).hit p j ↔ p ∣ r+q*j := by
  change p ∣ ((progression q r).value (j:ℤ)).natAbs ↔ _
  have hv : (progression q r).value (j:ℤ) = ((r+q*j : ℕ):ℤ) := by simp [AffinePair.value,progression]
  rw [hv,Int.natAbs_natCast]

private theorem progression_roots {p q r : ℕ} (hp : p.Prime) (hr : r.Coprime q) :
    ((progression q r).roots p).card = if p ∣ q then 0 else 1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hq : p ∣ q
  · have hq0 := (ZMod.natCast_eq_zero_iff q p).mpr hq
    have hr0 : (r:ZMod p) ≠ 0 := fun he => hp.not_dvd_one
      (hr.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff ..).mp he) hq)
    have he : (progression q r).roots p = ∅ := by
      ext t
      simp [AffinePair.mem_roots,progression,AffinePair.value,hq0,hr0]
    simp [he,hq]
  · have hq0 : (q:ZMod p) ≠ 0 := fun he => hq ((ZMod.natCast_eq_zero_iff ..).mp he)
    have he : (progression q r).roots p = {-(r:ZMod p)/(q:ZMod p)} := by
      ext t
      simp only [AffinePair.mem_roots,progression,AffinePair.value,Nat.cast_one,Nat.cast_zero,
        zero_mul,sub_zero,mul_one,mem_singleton]
      rw [eq_div_iff hq0]
      constructor <;> intro h <;> linear_combination h
    simp [he,hq]

private theorem factor_pos {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    0 < ∏ p ∈ P, (1-1/(p:ℝ)) := by
  apply prod_pos
  intro p h
  have h1 : (1:ℝ)<p := by exact_mod_cast (hp p h).one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h1)

private theorem factor_of_divisors {q : ℕ} (hq : 0<q) :
    modelFactor q.primeFactors = (q:ℝ)/q.totient := by
  have hφ := congrArg (fun z : ℚ => (z:ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at hφ
  rw [hφ,modelFactor]
  simp only [←one_div] at *
  field_simp [ne_of_gt (by exact_mod_cast hq : (0:ℝ)<q),
    (factor_pos (fun _ h => Nat.prime_of_mem_primeFactors h)).ne']

private theorem normalized_density {P : Finset ℕ} {q r : ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hq : 0<q) (hr : r.Coprime q) (hsub : q.primeFactors ⊆ P) :
    (∏ p ∈ P, (1-(progression q r).density p)) * modelFactor P = (q:ℝ)/q.totient := by
  let D := q.primeFactors
  let f := fun p => 1-(progression q r).density p
  let g := fun p : ℕ => 1-1/(p:ℝ)
  have hone : (∏ p ∈ D, f p) = 1 := by
    apply prod_eq_one
    intro p h
    simp [f,AffinePair.density,progression_roots (Nat.prime_of_mem_primeFactors h) hr,
      Nat.dvd_of_mem_primeFactors h]
  have hrest : (∏ p ∈ P \ D, f p) = ∏ p ∈ P \ D, g p := by
    apply prod_congr rfl
    intro p h
    obtain ⟨hm,hnot⟩ := mem_sdiff.mp h
    have hnd : ¬p ∣ q := fun hd => hnot (Nat.mem_primeFactors.mpr ⟨hp p hm,hd,hq.ne'⟩)
    simp [f,g,AffinePair.density,progression_roots (hp p hm) hr,hnd]
  have hpos : 0 < ∏ p ∈ P \ D, g p := factor_pos (fun p h => hp p (mem_sdiff.mp h).1)
  change (∏ p ∈ P,f p) * (∏ p ∈ P, g p)⁻¹ = _
  rw [←prod_sdiff (f:=f) hsub,←prod_sdiff (f:=g) hsub,hone,hrest,mul_one]
  calc
    _ = modelFactor D := by
      let u := ∏ p ∈ P \ D, g p
      let v := ∏ p ∈ D, g p
      change u*(u*v)⁻¹ = v⁻¹
      calc u*(u*v)⁻¹ = v⁻¹*(u*u⁻¹) := by rw [mul_inv_rev]; ring
           _ = v⁻¹ := by rw [mul_inv_cancel₀ hpos.ne',mul_one]
    _ = _ := factor_of_divisors hq

private def apStart (q r x : ℕ) := (x-r)/q+1

private def apLength (q r x H : ℕ) := (x+H-r)/q-(x-r)/q

private theorem in_progression {q r x H j : ℕ} (hq : 0<q) (hrx : r≤x) :
    j ∈ Ico (apStart q r x) (apStart q r x+apLength q r x H) ↔ r+q*j ∈ Ioc x (x+H) := by
  have hlow : (x-r)/q ≤ (x+H-r)/q := Nat.div_le_div_right (by omega)
  have hrange : j ∈ Ico (apStart q r x) (apStart q r x+apLength q r x H) ↔
      (x-r)/q<j ∧ j≤(x+H-r)/q := by
    simp only [apStart,apLength,mem_Ico]
    omega
  rw [hrange, Nat.div_lt_iff_lt_mul hq,Nat.le_div_iff_mul_le hq,Nat.mul_comm j q,mem_Ioc]
  omega

private theorem progression_sum {E : Type*} [AddCommMonoid E] {q x H : ℕ} [NeZero q]
    (r : ZMod q) (hrx : r.val≤x) (f : ℕ→E) :
    ∑ m ∈ (Ioc x (x+H)).filter (fun n : ℕ => (n:ZMod q) = r), f m =
      ∑ j ∈ Ico (apStart q r.val x) (apStart q r.val x + apLength q r.val x H), f (r.val+q*j) := by
  let I := Ioc x (x+H)
  let J := Ico (apStart q r.val x) (apStart q r.val x+apLength q r.val x H)
  let v := fun j : ℕ => r.val+q*j
  have hv : Set.InjOn v (↑J : Set ℕ) := fun _ _ _ _ he =>
    Nat.mul_left_cancel (NeZero.pos q) (Nat.add_left_cancel he)
  have hset : J.image v = I.filter (fun n : ℕ => (n:ZMod q)=r) := by
    ext n
    constructor
    · intro hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
      exact mem_filter.mpr ⟨(in_progression (NeZero.pos q) hrx).mp hj,by simp [v]⟩
    · intro hn
      obtain ⟨hi,he⟩ := mem_filter.mp hn
      have hremainder := congrArg ZMod.val he
      rw [ZMod.val_natCast] at hremainder
      have heq : v (n/q) = n := by dsimp [v]; rw [←hremainder]; exact Nat.mod_add_div ..
      have hmi : v (n/q) ∈ I := by rwa [heq]
      exact mem_image.mpr ⟨n/q,(in_progression (NeZero.pos q) hrx).mpr hmi,heq⟩
  change (∑ n ∈ I.filter _, f n) = ∑ j ∈ J, f (v j)
  rw [←hset,sum_image hv]

private theorem progression_length_bounds {q r x H : ℕ} (hq : 0<q) (hrx : r≤x) :
    H ≤ q*(apLength q r x H)+q ∧ q*(apLength q r x H) ≤ H+q := by
  let u := (x-r)/q
  let v := (x+H-r)/q
  let n := apLength q r x H
  have huv : u≤v := Nat.div_le_div_right (by omega)
  have hadd : u+n = v := by dsimp [u,n,apLength,v]; omega
  have hid := congrArg (fun m : ℕ => q*m) hadd
  change q*(u+n)=q*v at hid
  rw [Nat.mul_add] at hid
  have hfirst : (x-r) % q + q*u = x-r := Nat.mod_add_div ..
  have hlast : (x+H-r) % q + q*v = x+H-r := Nat.mod_add_div ..
  have hb := Nat.mod_lt (x-r) hq
  have he := Nat.mod_lt (x+H-r) hq
  change H≤q*n+q ∧ q*n≤H+q
  omega

private theorem progression_model_mass (P : Finset ℕ) {q x H : ℕ} [NeZero q]
    (r : ZMod q) (hrx : r.val≤x) :
    ∑ m ∈ (Ioc x (x+H)).filter (fun m : ℕ => (m:ZMod q)=r), modelWeight P m =
    (((progression q r.val).survivors P (apStart q r.val x) (apLength q r.val x H)).card:ℝ) * modelFactor P := by
  rw [progression_sum r hrx]
  let I := Ico (apStart q r.val x) (apStart q r.val x+apLength q r.val x H)
  have hset : (progression q r.val).survivors P (apStart q r.val x) (apLength q r.val x H) =
      I.filter (fun j => ∀ p ∈ P, ¬p ∣ r.val+q*j) := by
    unfold AffinePair.survivors
    apply filter_congr
    intro j _
    simp only [progression_hit]
  rw [hset]
  unfold modelWeight
  rw [←sum_filter]
  simp [I]

private theorem factors_in_model (J : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ q : ℕ, 0<q → (q:ℝ) ≤ (Real.log X)^J →
      q.primeFactors ⊆ scalePrimes X := by
  let W := fun X : ℕ => Real.log (X:ℝ)
  have ht : Filter.Tendsto W Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1/10)).bound
    (by positivity : (0:ℝ) < 1/((J:ℝ)+1))
  filter_upwards [ht.eventually hsmall, ht.eventually_ge_atTop 2] with X hs hx
  intro q hq hbound p hp
  have hW : 0<W X := by linarith
  have hL : 0<Real.log (W X) := Real.log_pos (by linarith)
  have hlog : Real.log (W X) ≤ 1/((J:ℝ)+1)*(W X)^(1/10:ℝ) := by
    simpa only [Real.rpow_one,Real.norm_eq_abs, abs_of_pos hL,
      abs_of_nonneg (Real.rpow_nonneg hW.le _)] using hs
  have hmul : ((J:ℝ)+1)*Real.log (W X) ≤ (W X)^(1/10:ℝ) := by
    have heq : 1/((J:ℝ)+1)*(W X)^(1/10:ℝ) = (W X)^(1/10:ℝ)/((J:ℝ)+1) := by ring
    rw [heq] at hlog
    exact (mul_comm ..).le.trans ((le_div_iff₀ (by positivity)).mp hlog)
  have hprod : (W X)^J < Real.exp ((W X)^(1/10:ℝ)) := by
    apply (Real.log_lt_iff_lt_exp (pow_pos hW _)).mp
    rw [Real.log_pow]
    linarith
  exact (mem_scalePrimes X p).mpr ⟨Nat.prime_of_mem_primeFactors hp,
    ((by exact_mod_cast Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors hp) : (p:ℝ) ≤ q).trans hbound).trans_lt hprod⟩

/-- The model has the progression main term uniformly in every reduced residue of a small modulus. -/
theorem cramer_progression_mass (A J : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ (q : ℕ) [NeZero q] (x H : ℕ) (r : ZMod q),
      q ≤ x → IsUnit r → (q:ℝ) ≤ (Real.log X)^J → (X:ℝ)^(4/9:ℝ) ≤ H →
      |(∑ m ∈ (Ioc x (x+H)).filter (fun n : ℕ => (n:ZMod q)=r), cramerWeight X m) -
        (H:ℝ)/q.totient| ≤ H/(Real.log X)^A := by
  let K := A+5
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hqpow := (isLittleO_log_rpow_rpow_atTop (J:ℝ) (by norm_num : (0:ℝ)<1/9)).bound
    (by norm_num : (0:ℝ)<1/2)
  have hcost := (isLittleO_log_rpow_rpow_atTop (↑(A+J:ℕ):ℝ) (by norm_num : (0:ℝ)<4/9)).bound
    (by norm_num : (0:ℝ)<1/2)
  filter_upwards [AffinePair.eventual_survivor_error K,modelWeight_upper,cutoff_bounds,factors_in_model J,
    ht.eventually_ge_atTop 2,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hqpow,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hcost,Filter.eventually_ge_atTop (2:ℕ)]
    with X hsieve hweight hcut hsubset hl hqsmall hcostX hX
  intro q _ x H r hqx hr hq hH
  let P := scalePrimes X
  let W := Real.log (X:ℝ)
  let L := progression q r.val
  let len := apLength q r.val x H
  let s := apStart q r.val x
  let V := ∏ p ∈ P, (1-L.density p)
  let F := modelFactor P
  let G := (q:ℝ)/q.totient
  change 2≤W at hl
  have hW : 0<W := by linarith
  have hx1 : (1:ℝ)≤X := by exact_mod_cast (by omega : 1≤X)
  have hXp : 0<(X:ℝ) := by linarith
  have hqpos := NeZero.pos q
  have hqp : (0:ℝ)<q := by exact_mod_cast hqpos
  have hrx := r.val_lt.le.trans hqx
  have hrc : r.val.Coprime q := (ZMod.isUnit_iff_coprime r.val q).mp (by simpa using hr)
  have hp (p : ℕ) (h : p∈P) := ((mem_scalePrimes X p).mp h).1
  obtain ⟨hz,hzX,hlogz⟩ := hcut X hX le_rfl
  have hmax (p : ℕ) (h : p ∈ P) := (mem_range.mp (mem_filter.mp h).1).le
  have hnorm : V*F=G := normalized_density hp hqpos hrc (hsubset q hqpos hq)
  obtain ⟨hr₁,hr₂⟩ := progression_length_bounds (H:=H) hqpos hrx
  have hrlo : (H:ℝ) ≤ q*(len:ℝ)+q := by exact_mod_cast hr₁
  have hrhi : (q:ℝ)*(len:ℝ) ≤ H+q := by exact_mod_cast hr₂
  have hround : |(len:ℝ)-(H:ℝ)/q| ≤ 1 := by
    rw [show (len:ℝ)-(H:ℝ)/q = ((q:ℝ)*len-H)/q by field_simp,abs_div,abs_of_pos hqp,div_le_one hqp,abs_le]
    constructor <;> linarith
  have hpq : W^J ≤ (1/2:ℝ)*(X:ℝ)^(1/9:ℝ) := by
    simpa only [W,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)] using hqsmall
  have hscale : 2*(q:ℝ)*(X:ℝ)^(1/3:ℝ) ≤ H := by
    calc _ ≤ (X:ℝ)^(1/9:ℝ)*(X:ℝ)^(1/3:ℝ) :=
           mul_le_mul_of_nonneg_right (by change (q:ℝ) ≤ W^J at hq; linarith) (Real.rpow_nonneg hXp.le _)
         _ = (X:ℝ)^(4/9:ℝ) := by rw [←Real.rpow_add hXp]; norm_num
         _ ≤ _ := hH
  have hlen : (X:ℝ)^(1/3:ℝ) ≤ len := by
    have hunit := Real.one_le_rpow hx1 (by norm_num : (0:ℝ)≤1/3)
    apply le_of_mul_le_mul_left ?_ hqp
    nlinarith [mul_le_mul_of_nonneg_left hunit hqp.le]
  have hHp : (1:ℝ) ≤ H := (Real.one_le_rpow hx1 (by norm_num : (0:ℝ)≤4/9)).trans hH
  have hlenH : (len:ℝ) ≤ 2*H := by
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hqpos
    have hh := (abs_le.mp hround).2
    have hd : (H:ℝ)/q ≤ H := div_le_self (Nat.cast_nonneg H) hq1
    linarith
  have hroots (p : ℕ) (h : p ∈ P) : (L.roots p).card ≤ 2 := by
    rw [show (L.roots p).card = _ from progression_roots (hp p h) hrc]
    split <;> decide
  have hactual := hsieve L P (cutoff X) s len hroots hp hmax hz hzX hlogz hlen
  have hfac0 : 0 ≤ F := zero_le_one.trans (one_le_factor P hp)
  have hfac : F ≤ W^3 := by
    have hone : ∀ p∈P, ¬p∣1 := fun p h => (hp p h).not_dvd_one
    simpa only [modelWeight,ite_eq_left hone] using hweight P hp (fun p h => (hmax p h).trans hzX) 1
  have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hqpos
  have hG : G ≤ q := div_le_self hqp.le hφ
  have hG0 : 0≤G := div_nonneg hqp.le (Nat.cast_nonneg _)
  have hgc : G ≤ H/(2*W^A) := by
    have hh : W^(A+J) ≤ (1/2:ℝ)*(X:ℝ)^(4/9:ℝ) := by
      simpa only [W,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)] using hcostX
    apply hG.trans
    apply (le_div_iff₀ (by positivity)).mpr
    rw [pow_add] at hh
    have hb := mul_le_mul_of_nonneg_right hq (pow_nonneg hW.le A)
    change (q:ℝ)*W^A ≤ W^J*W^A at hb
    linarith
  have hsmall : ((len:ℝ)/W^K)*W^3 ≤ H/(2*W^A) := by
    have hw2 : (4:ℝ) ≤ W^2 := by nlinarith [sq_nonneg (W-2)]
    calc _ ≤ (2*(H:ℝ)/W^K)*W^3 :=
           mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlenH (by positivity)) (by positivity)
         _ = (2*(H:ℝ))/(W^A*W^2) := by dsimp only [K]; rw [pow_add]; field_simp
         _ ≤ _ := by
           apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
           nlinarith [mul_le_mul_of_nonneg_left hw2 (mul_nonneg (Nat.cast_nonneg H) (pow_nonneg hW.le A))]
  let S := ((L.survivors P s len).card : ℝ)
  have hmain : |(S-len*V)*F| ≤ H/(2*W^A) := by
    rw [abs_mul,abs_of_nonneg hfac0]
    exact (mul_le_mul hactual hfac hfac0 (by positivity)).trans hsmall
  have hround' : |((len:ℝ) - (H:ℝ)/q)*G| ≤ H/(2*W^A) := by
    rw [abs_mul,abs_of_nonneg hG0]
    exact (mul_le_of_le_one_left hG0 hround).trans hgc
  have heq : S*F - (H:ℝ)/q.totient = (S-len*V)*F + ((len:ℝ)-H/q)*G := by
    rw [sub_mul,sub_mul,mul_assoc,hnorm]
    dsimp only [G]
    field_simp
    ring
  simp_rw [←model_eq_cramer]
  rw [progression_model_mass P r hrx]
  change |S*F-(H:ℝ)/q.totient| ≤ (H:ℝ)/W^A
  rw [heq]
  exact (abs_add_le ..).trans ((add_le_add hmain hround').trans_eq (by ring))

private noncomputable def excess (m : ℕ) : ℝ := ArithmeticFunction.vonMangoldt m - primeWeight m

private theorem excess_nonneg (m : ℕ) : 0 ≤ excess m := sub_nonneg.mpr (prime_le_mangoldt m)

private theorem total_excess (A : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, (∑ m ∈ Ioc 0 (3*X), excess m) ≤ (X:ℝ)/(Real.log X)^A := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D := 2*|C|+1
  have hD : 0<D := by dsimp [D]; positivity
  have h := (isLittleO_log_rpow_rpow_atTop (A:ℝ) (by norm_num : (0:ℝ)<1/2)).bound
    (show (0:ℝ)<1/D by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h,Filter.eventually_ge_atTop (2:ℕ)]
    with X hx hX
  have hl : 0<Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1<X))
  have hL : (Real.log X)^A ≤ (1/D)*Real.sqrt X := by
    simpa only [Real.rpow_natCast,←Real.sqrt_eq_rpow,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hl.le _),abs_of_nonneg (Real.sqrt_nonneg _)] using hx
  have hnorm : (∑ m ∈ Ioc 0 (3*X), excess m) =
      Chebyshev.psi ((3*X:ℕ):ℝ) - Chebyshev.theta ((3*X:ℕ):ℝ) := by
    simp only [Chebyshev.psi,Chebyshev.theta,Nat.floor_natCast,excess,sum_sub_distrib,sum_filter,primeWeight]
  have hs : Real.sqrt ((3*X:ℕ):ℝ) ≤ 2*Real.sqrt X := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) X]
  calc
    _ = _ := hnorm
    _ ≤ C*Real.sqrt ((3*X:ℕ):ℝ) := hC _
    _ ≤ |C| * (2*Real.sqrt X) := mul_le_mul (le_abs_self _) hs (Real.sqrt_nonneg _) (abs_nonneg _)
    _ ≤ D*Real.sqrt X := by dsimp [D]; nlinarith [Real.sqrt_nonneg (X:ℝ)]
    _ ≤ _ := by
      apply (le_div_iff₀ (pow_pos hl _)).mpr
      calc _ ≤ (D*Real.sqrt X)*((1/D)*Real.sqrt X) :=
             mul_le_mul_of_nonneg_left hL (mul_nonneg hD.le (Real.sqrt_nonneg _))
           _ = (Real.sqrt X)^2 := by field_simp
           _ = _ := Real.sq_sqrt (Nat.cast_nonneg _)

private theorem sum_window_mass (weight : ℕ → ℝ) (hw : ∀ m, 0≤weight m) {X H : ℕ} (hH : H≤X) :
    (∑ x ∈ Ico X (2*X), ∑ m ∈ Ioc x (x+H), weight m) ≤
      (H:ℝ)*(∑ m ∈ Ioc 0 (3*X), weight m) := by
  let I := Ico X (2*X)
  let S := Ioc 0 (3*X)
  have row (x : ℕ) (hx : x∈I) :
      (∑ m ∈ Ioc x (x+H), weight m) = ∑ m ∈ S, if m ∈ Ioc x (x+H) then weight m else 0 := by
    rw [←sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext m
    simp only [mem_filter,mem_Ioc,S]
    have := mem_Ico.mp hx
    omega
  have col (m : ℕ) : (I.filter (fun x => m ∈ Ioc x (x+H))).card ≤ H := by
    have sub : I.filter (fun x => m ∈ Ioc x (x+H)) ⊆ Ico (m-H) m := by
      intro x hx
      have h := mem_Ioc.mp (mem_filter.mp hx).2
      exact mem_Ico.mpr ⟨by omega,h.1⟩
    apply (card_le_card sub).trans
    rw [Nat.card_Ico]; omega
  calc
    _ = ∑ x ∈ I, ∑ m ∈ S, if m ∈ Ioc x (x+H) then weight m else 0 := sum_congr rfl row
    _ = ∑ m ∈ S, ∑ x ∈ I, if m ∈ Ioc x (x+H) then weight m else 0 := sum_comm
    _ ≤ ∑ m ∈ S, (H:ℝ)*weight m := by
      apply sum_le_sum
      intro m _
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast col m) (hw m)
    _ = _ := (mul_sum ..).symm

private theorem start_budget_of_mass {X H A : ℕ} (weight : ℕ → ℝ) (hw : ∀ m, 0≤weight m)
    (h2 : 2≤X) (hH : 0<H) (hHX : H≤X)
    (hX : (∑ m ∈ Ioc 0 (3*X), weight m) ≤ X/(Real.log X)^(2*A)) :
    ∃ B : Finset ℕ, (B.card:ℝ) ≤ X/(Real.log X)^A ∧ ∀ x ∈ Ico X (2*X), x ∉ B →
      (∑ m ∈ Ioc x (x+H), weight m) ≤ H/(Real.log X)^A := by
  let I := Ico X (2*X)
  let f := fun x => ∑ m ∈ Ioc x (x+H), weight m
  let η := (H:ℝ)/(Real.log X)^A
  let B := I.filter (fun x => η < f x)
  have hl := Real.log_pos (by exact_mod_cast (by omega : 1<X) : (1:ℝ)<X)
  have hη : 0<η := div_pos (by exact_mod_cast hH) (pow_pos hl _)
  have htotal : (B.card:ℝ)*η ≤ ((X:ℝ)/(Real.log X)^A)*η := by
    calc _ = ∑ _x ∈ B, η := by simp
         _ ≤ ∑ x ∈ B, f x := sum_le_sum (fun x hx => (mem_filter.mp hx).2.le)
         _ ≤ ∑ x ∈ I, f x := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
           (fun x _ _ => sum_nonneg (fun m _ => hw m))
         _ ≤ (H:ℝ)*(∑ m ∈ Ioc 0 (3*X),weight m) := sum_window_mass weight hw hHX
         _ ≤ (H:ℝ)*((X:ℝ)/(Real.log X)^(2*A)) := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg H)
         _ = _ := by dsimp [η]; rw [show 2*A=A+A by omega,pow_add]; ring
  refine ⟨B,le_of_mul_le_mul_right htotal hη,?_⟩
  intro x hx hnot
  exact le_of_not_gt (fun h => hnot (mem_filter.mpr ⟨hx,h⟩))

theorem prime_power_start_budget (A : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ, 0<H → H≤X →
      ∃ B : Finset ℕ, (B.card:ℝ) ≤ X/(Real.log X)^A ∧ ∀ x ∈ Ico X (2*X), x ∉ B →
      (∑ m ∈ Ioc x (x+H), excess m) ≤ H/(Real.log X)^A := by
  filter_upwards [total_excess (2*A),Filter.eventually_ge_atTop (2:ℕ)] with X hX h2
  intro H hH hHX
  exact start_budget_of_mass excess excess_nonneg h2 hH hHX hX

private theorem nonunit_zero {X q m : ℕ} [NeZero q] (hqm : q < m) (hpr : q.primeFactors ⊆ scalePrimes X)
    (hnu : ¬IsUnit (m:ZMod q)) : primeWeight m = 0 ∧ cramerWeight X m = 0 := by
  have hnc : ¬m.Coprime q := fun h => hnu ((ZMod.isUnit_iff_coprime ..).mpr h)
  have hnp : ¬m.Prime := fun hp => hnc (hp.coprime_iff_not_dvd.mpr
    (fun hd => (not_le_of_gt hqm) (Nat.le_of_dvd (NeZero.pos q) hd)))
  obtain ⟨p,hp,hpm,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  refine ⟨by simp [primeWeight,hnp],?_⟩
  rw [←model_eq_cramer,modelWeight,ite_eq_right]
  exact fun h => h p (hpr (Nat.mem_primeFactors.mpr ⟨hp,hpq,NeZero.ne q⟩)) hpm

private theorem residue_twist {q : ℕ} [NeZero q] {z : ℂ} (hz : z^q=1)
    (I : Finset ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ I, (f n:ℂ)*z^n) = ∑ r : ZMod q,
      ((∑ n ∈ I.filter (fun n : ℕ => (n:ZMod q)=r), f n : ℝ):ℂ)*z^r.val := by
  rw [←sum_fiberwise I (fun n : ℕ => (n:ZMod q)) (fun n => (f n:ℂ)*z^n)]
  apply sum_congr rfl
  intro r _
  rw [Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro n hn
  have hc := congrArg ZMod.val (mem_filter.mp hn).2
  rw [ZMod.val_natCast] at hc
  have h : z^n = z^(Nat.mod n q) := by
    calc z^n = z^(Nat.mod n q+q*(n/q)) := congrArg _ (Nat.mod_add_div n q).symm
         _ = _ := by rw [pow_add,pow_mul,hz,one_pow,mul_one]
  rw [h]
  exact congrArg (fun t : ℕ => (f n:ℂ)*z^t) hc

private theorem fixed_denominator {X x H q : ℕ} [NeZero q] (hqx : q≤x)
    (hsub : q.primeFactors ⊆ scalePrimes X) {e : ℝ} (he : 0≤e)
    (hpower : (∑ m ∈ Ioc x (x+H), excess m) ≤ e)
    (hP : ∀ r : ZMod q, IsUnit r →
      |(∑ m ∈ (Ioc x (x+H)).filter (fun m : ℕ => (m:ZMod q)=r), primeWeight m) -
        (H:ℝ)/q.totient| ≤ e)
    (hM : ∀ r : ZMod q, IsUnit r →
      |(∑ m ∈ (Ioc x (x+H)).filter (fun m : ℕ => (m:ZMod q)=r), cramerWeight X m) -
        (H:ℝ)/q.totient| ≤ e)
    (z : ℂ) (hz : ‖z‖=1) (hperiod : z^q=1) :
    ‖twistedError X x H z‖ ≤ e*(1+2*q) := by
  let I := Ioc x (x+H)
  let f := fun m => primeWeight m - cramerWeight X m
  have hdiff : twistedError X x H z =
      (∑ m ∈ I, (excess m : ℂ)*z^m) + ∑ m ∈ I, (f m : ℂ)*z^m := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro m _
    simp only [excess,f,Complex.ofReal_sub]
    ring
  have hleft : ‖∑ m ∈ I, (excess m : ℂ)*z^m‖ ≤ e := by
    apply (norm_sum_le ..).trans
    apply le_trans _ hpower
    apply sum_le_sum
    intro m _
    simp only [norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (excess_nonneg m)]
    exact le_rfl
  have hclass (r : ZMod q) : |∑ n ∈ I.filter (fun n : ℕ => (n:ZMod q)=r), f n| ≤ 2*e := by
    by_cases hr : IsUnit r
    · have hp := hP r hr
      have hm := hM r hr
      dsimp only [f,I]
      rw [sum_sub_distrib,abs_le]
      obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
      obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
      constructor <;> linarith
    · have hzero : ∑ n ∈ I.filter (fun n : ℕ => (n:ZMod q)=r), f n = 0 := by
        apply sum_eq_zero
        intro n hn
        obtain ⟨hni,heq⟩ := mem_filter.mp hn
        have hu : ¬IsUnit (n:ZMod q) := fun h => hr (heq ▸ h)
        obtain ⟨hp,hm⟩ := nonunit_zero (hqx.trans_lt (mem_Ioc.mp hni).1) hsub hu
        simp [f,hp,hm]
      rw [hzero,abs_zero]
      linarith
  have hright : ‖∑ m ∈ I, (f m : ℂ)*z^m‖ ≤ (q:ℝ)*(2*e) := by
    rw [residue_twist hperiod]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _r : ZMod q, 2*e := by
        apply sum_le_sum
        intro r _
        simpa only [norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs] using hclass r
      _ = _ := by simp [ZMod.card]
  rw [hdiff]
  exact (norm_add_le ..).trans ((add_le_add hleft hright).trans_eq (by ring))

/-- Exact rational phases with one set of exceptional starting points for all small moduli. -/
theorem rational_full (A : ℕ) (b : ℕ := 23) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → 2≤X →
      (X:ℝ)^(11/24:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
      ∃ B : Finset ℕ, (B.card:ℝ) ≤ C*X/(Real.log X)^A ∧
      ∀ x ∈ Ico X (2*X), x ∉ B → ∀ q : ℕ, 0<q → (q:ℝ) ≤ (Real.log X)^b →
      ∀ z : ℂ, ‖z‖=1 → z^q=1 → ‖twistedError X x H z‖ ≤ H/(Real.log X)^A := by
  let K := A+(2+b)
  obtain ⟨D,hD,T,hprime⟩ := prime_progression_typical K b
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ht := Real.tendsto_log_atTop.comp hn
  have hsmall := (isLittleO_log_rpow_rpow_atTop (↑(b*2:ℕ):ℝ) (by norm_num : (0:ℝ)<1/72)).bound
    (by norm_num : (0:ℝ)<1)
  have hgrowth := (ht.eventually_ge_atTop 2).and
    ((hn.eventually hsmall).and (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp hn).eventually_ge_atTop 2))
  have hall := (cramer_progression_mass K b).and ((factors_in_model b).and
    ((prime_power_start_budget K).and hgrowth))
  obtain ⟨U,hU⟩ := Filter.eventually_atTop.mp hall
  refine ⟨D+1,by linarith,max U T,?_⟩
  intro X H hT hX hmin hhigh
  let l := Real.log (X:ℝ)
  let Q := Icc 1 ⌊l^b⌋₊
  obtain ⟨hmodel,hfactors,hpowers,hl,hPower,hquarter⟩ := hU X (le_of_max_le_left hT)
  change 2≤l at hl
  change 2 ≤ (X:ℝ)^(1/4:ℝ) at hquarter
  have hlp : 0<l := by linarith
  have hx1 : (1:ℝ)≤X := by exact_mod_cast (by omega : 1≤X)
  have hXpos : (0:ℝ)<X := by linarith
  have hunit := Real.one_le_rpow hx1 (by norm_num : (0:ℝ)≤11/24)
  have hHp : 0<H := by exact_mod_cast (by linarith : (0:ℝ)<H)
  have hupper : (H:ℝ) ≤ (X:ℝ)/2 := by
    have hh := mul_le_mul hquarter hhigh (Nat.cast_nonneg H) (Real.rpow_nonneg hXpos.le _)
    rw [←Real.rpow_add hXpos,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one] at hh
    linarith
  have hHX : H ≤ X := by exact_mod_cast hupper.trans (by linarith : (X:ℝ)/2 ≤ X)
  have hsmallq : l^(b*2) ≤ (X:ℝ)^(1/72:ℝ) := by
    simpa only [l,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _),one_mul] using hPower
  have hbound (j : ↥Q) : (j.val:ℝ) ≤ l^b :=
    (Nat.cast_le.mpr (mem_Icc.mp j.property).2).trans (Nat.floor_le (pow_nonneg hlp.le _))
  have hscale (j : ↥Q) : (j.val:ℝ)^2*(X:ℝ)^(4/9:ℝ) ≤ H := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg j.val) (hbound j) 2
    rw [←pow_mul] at hh
    calc
      _ ≤ (X:ℝ)^(1/72:ℝ)*(X:ℝ)^(4/9:ℝ) :=
        mul_le_mul_of_nonneg_right (hh.trans hsmallq) (Real.rpow_nonneg hXpos.le _)
      _ = (X:ℝ)^(11/24:ℝ) := by rw [←Real.rpow_add hXpos]; norm_num
      _ ≤ _ := hmin
  have hdata (j : ↥Q) := @hprime j.val ⟨(show 0 < j.val from (mem_Icc.mp j.property).1).ne'⟩ X H
    (le_of_max_le_right hT) hX hHp hupper (hscale j) (hbound j)
  choose E hE hgood using hdata
  let bad := Q.attach.biUnion E
  obtain ⟨B,hB,hPowers⟩ := hpowers H hHp hHX
  have hQ : ((Q.attach.card:ℕ):ℝ) ≤ l^b := by
    simpa [Q] using Nat.floor_le (pow_nonneg hlp.le b)
  have hK : l^A ≤ l^K := pow_le_pow_right₀ (by linarith) (by dsimp [K]; omega)
  have hcost : X/l^K ≤ (X:ℝ)/l^A := div_le_div_of_nonneg_left (Nat.cast_nonneg X) (pow_pos hlp _) hK
  have hbad : (bad.card:ℝ) ≤ D*X/l^A := by
    have hc : (bad.card:ℝ) ≤ ∑ j ∈ Q.attach,((E j).card:ℝ) := by exact_mod_cast (card_biUnion_le (s:=Q.attach) (t:=E))
    calc _ ≤ _ := hc
         _ ≤ ∑ _j ∈ Q.attach,D*X/l^K := sum_le_sum (fun j _ => hE j)
         _ = (Q.attach.card:ℝ)*(D*X/l^K) := by simp
         _ ≤ l^(2+b)*(D*X/l^K) := mul_le_mul_of_nonneg_right
           (hQ.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by positivity)
         _ = _ := by dsimp only [K]; rw [pow_add l A (2+b)]; field_simp
  refine ⟨bad ∪ B,?_,?_⟩
  · have hc : ((bad ∪ B).card : ℝ) ≤ bad.card+B.card := by exact_mod_cast card_union_le bad B
    exact hc.trans ((add_le_add hbad (hB.trans hcost)).trans_eq (by change _ = (D+1)*X/l^A; ring))
  · intro x hx hclean q hq hqmax z hz hperiod
    let : NeZero q := ⟨hq.ne'⟩
    let j : ↥Q := ⟨q,mem_Icc.mpr ⟨hq,Nat.le_floor hqmax⟩⟩
    have hex : x ∉ E j := fun he => hclean (mem_union_left _ (mem_biUnion.mpr ⟨j,mem_attach _ _,he⟩))
    have hqX : q ≤ X := by
      have hqmax' : (q:ℝ) ≤ l^b := hqmax
      have hpowX : (X:ℝ)^(1/72:ℝ) ≤ X := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/72:ℝ)≤1)
      have hh : l^b ≤ l^(b*2) := pow_le_pow_right₀ (by linarith) (by omega)
      exact_mod_cast hqmax'.trans (hh.trans (hsmallq.trans hpowX))
    have hqx := hqX.trans (mem_Ico.mp hx).1
    have he := fixed_denominator hqx (hfactors q hq hqmax) (e:=(H:ℝ)/l^K) (by positivity)
      (hPowers x hx (fun h => hclean (mem_union_right _ h))) (hgood j x hx hex)
      (fun r hr => hmodel q x H r hqx hr hqmax ((Real.rpow_le_rpow_of_exponent_le hx1
        (by norm_num : (4/9:ℝ)≤11/24)).trans hmin)) z hz hperiod
    have h1 : 1 ≤ l^b := one_le_pow₀ (by linarith)
    have htwo : 3 ≤ l^2 := by nlinarith [sq_nonneg (l-2)]
    have hbudget : 1+2*(q:ℝ) ≤ l^(2+b) := by
      calc _ ≤ 3*l^b := by change (q:ℝ) ≤ l^b at hqmax; linarith
           _ ≤ l^2*l^b := mul_le_mul_of_nonneg_right htwo (pow_nonneg hlp.le _)
           _ = _ := (pow_add l 2 b).symm
    exact he.trans ((mul_le_mul_of_nonneg_left hbudget (by positivity)).trans_eq (by
      change ((H:ℝ)/l^K)*l^(2+b) = (H:ℝ)/l^A
      dsimp only [K]; rw [pow_add l A (2+b)]; field_simp))

def smallOrder (X : ℕ) (w : ℂ) (b : ℕ := 23) : Prop := ∃ q : ℕ, 0<q ∧ (q:ℝ) ≤ (Real.log X)^b ∧ w^q=1

theorem rational_maximal (A : ℕ) (b : ℕ := 23) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → 2≤X →
      (X:ℝ)^(17/36:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
      ∃ B : Finset ℕ, (B.card:ℝ) ≤ C*X/(Real.log X)^A ∧ ∀ x ∈ Ico X (2*X), x ∉ B →
      ∀ t ≤ H, ∀ w : ℂ, ‖w‖=1 → smallOrder X w b → ‖twistedError X x t w‖ ≤ H/(Real.log X)^A := by
  apply maximal_family (fun X w => smallOrder X w b) _ A
  intro E
  obtain ⟨D,hD,T,h⟩ := rational_full E b
  refine ⟨D,hD,T,?_⟩
  intro X H hT hX hlo hup
  obtain ⟨B,hB,good⟩ := h X H hT hX hlo hup
  refine ⟨B,hB,?_⟩
  rintro x hx hnot w hw ⟨q,hq,hsize,hperiod⟩
  exact good x hx hnot q hq hsize w hw hperiod

def onMajorArc (X H J : ℕ) (z : ℂ) (b : ℕ := 23) : Prop :=
  ∃ w : ℂ, ‖w‖=1 ∧ smallOrder X w b ∧ (H:ℝ)*‖z-w‖ ≤ (Real.log X)^J

/-- The estimate is simultaneous in all rational centers, their perturbations and the truncation. -/
theorem major_arcs (A J : ℕ) (b : ℕ := 23) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → 2≤X →
      (X:ℝ)^(17/36:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
      ∃ B : Finset ℕ, (B.card:ℝ) ≤ C*X/(Real.log X)^A ∧ ∀ x ∈ Ico X (2*X), x ∉ B →
      ∀ t ≤ H, ∀ z : ℂ, ‖z‖=1 → onMajorArc X H J z b → ‖twistedError X x t z‖ ≤ H/(Real.log X)^A := by
  let K := A+J+1
  obtain ⟨C,hC,T,h0⟩ := rational_maximal K b
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨T₁,hT₁⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop 2)
  refine ⟨C,hC,max T T₁,?_⟩
  intro X H hT hX hlo hup
  let l := Real.log (X:ℝ)
  have hl : 2≤l := hT₁ X (le_of_max_le_right hT)
  have hlp : 0<l := by linarith
  obtain ⟨B,hB,hgood⟩ := h0 X H (le_of_max_le_left hT) hX hlo hup
  have hK : l^A ≤ l^K := pow_le_pow_right₀ (by linarith) (by dsimp [K]; omega)
  refine ⟨B,hB.trans (div_le_div_of_nonneg_left (mul_nonneg hC.le (Nat.cast_nonneg X)) (pow_pos hlp _) hK),?_⟩
  rintro x hx hnot t htlen z hz ⟨w,hw,hper,hnear⟩
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  let f := fun m : ℕ => ((ArithmeticFunction.vonMangoldt m - cramerWeight X m : ℝ):ℂ)*w^m
  have hε := controlled_complex_twist f (x:=x) (t:=t) (B:=(H:ℝ)/l^K)
    (fun j hj => hgood x hx hnot j (hj.trans htlen) w hw hper) (z/w) (by rw [norm_div,hz,hw,div_one])
  have hphase : ‖1-z/w‖ = ‖z-w‖ := by
    rw [show 1-z/w = (w-z)/w by field_simp,norm_div,hw,div_one,norm_sub_rev]
  have hfrac : 1+(t:ℝ)*‖1-z/w‖ ≤ l^(J+1) := by
    rw [hphase]
    have hh := (mul_le_mul_of_nonneg_right (by exact_mod_cast htlen : (t:ℝ)≤H) (norm_nonneg _)).trans hnear
    have hj1 : 1≤l^J := one_le_pow₀ (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hl (pow_nonneg hlp.le J)
    change (t:ℝ)*‖z-w‖ ≤ l^J at hh
    rw [pow_succ]
    linarith
  have heq : (∑ m ∈ Ioc x (x+t), f m*(z/w)^m) = twistedError X x t z := by
    apply sum_congr rfl
    intro m _
    dsimp only [f]
    rw [mul_assoc,←mul_pow,show w*(z/w)=z by field_simp]
  rw [heq] at hε
  calc _ ≤ _ := hε
       _ ≤ ((H:ℝ)/l^K)*l^(J+1) := mul_le_mul_of_nonneg_left hfrac (by positivity)
       _ = _ := by
         change _ = (H:ℝ)/l^A
         rw [show K=A+(J+1) by dsimp [K]; omega,pow_add]
         field_simp

end RationalArcs

private def MinorEstimateAt (K b J : ℕ) : Prop :=
  ∃ D : ℝ, 0<D ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → 2≤X →
    (X:ℝ)^(17/36:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
    ∃ B : Finset ℕ, (B.card:ℝ) ≤ D*X/(Real.log X)^K ∧ ∀ x ∈ Ico X (2*X), x ∉ B →
    ∀ t ≤ H, ∀ z : ℂ, ‖z‖=1 → ¬RationalArcs.onMajorArc X H J z b →
      ‖twistedError X x t z‖ ≤ H/(Real.log X)^K

def MinorArcDiscorrelation : Prop := ∀ K : ℕ, ∃ J : ℕ, MinorEstimateAt K 23 J

private theorem linear_of_polylog_minor (hminor : ∀ K : ℕ, ∃ b J : ℕ, MinorEstimateAt K b J) :
    LinearDiscorrelation := by
  intro K
  obtain ⟨b,J,D,hD,T,hm⟩ := hminor K
  obtain ⟨C,hC,U,hM⟩ := RationalArcs.major_arcs K J b
  have hlog := (isLittleO_log_rpow_rpow_atTop (K:ℝ) (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1)
  obtain ⟨V,hV⟩ := Filter.eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlog)
  refine ⟨C+D+1,by linarith,max T (max U V),?_⟩
  intro X H hT hX hlo hup
  obtain ⟨B,hB,hbg⟩ := hm X H (by omega) hX hlo hup
  obtain ⟨E,hE,heg⟩ := hM X H (by omega) hX hlo hup
  let l := Real.log (X:ℝ)
  have hl : 0<l := Real.log_pos (by exact_mod_cast (by omega : 1<X))
  have hscale : l^K ≤ (X:ℝ) := by
    simpa only [l,Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hl.le _),
      abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ)≤X),one_mul] using hV X (by omega)
  refine ⟨insert (2*X) (E ∪ B),?_,?_⟩
  · have hc : ((insert (2*X) (E∪B)).card : ℝ) ≤ (E.card:ℝ)+B.card+1 := by
      exact_mod_cast (card_insert_le (2*X) (E∪B)).trans (Nat.add_le_add_right (card_union_le E B) 1)
    have hone := (one_le_div (pow_pos hl _)).mpr hscale
    exact hc.trans ((add_le_add (add_le_add hE hB) hone).trans_eq (by change _ = (C+D+1)*X/l^K; ring))
  · intro x hx hnot t ht z hz
    have hend : x ≠ 2*X := fun he => hnot (mem_insert.mpr (Or.inl he))
    obtain ⟨hlow,hhi⟩ := mem_Icc.mp hx
    have hin : x ∈ Ico X (2*X) := mem_Ico.mpr ⟨hlow,by omega⟩
    have hbound : ‖twistedError X x t z‖ ≤ H/l^K := by
      by_cases ha : RationalArcs.onMajorArc X H J z b
      · exact heg x hin (fun h => hnot (mem_insert_of_mem (mem_union_left _ h))) t ht z hz ha
      · exact hbg x hin (fun h => hnot (mem_insert_of_mem (mem_union_right _ h))) t ht z hz ha
    simpa only [twistedError,l,model_eq_cramer] using hbound

theorem linear_of_minor_arcs (hminor : MinorArcDiscorrelation) : LinearDiscorrelation :=
  linear_of_polylog_minor (fun K => ⟨23,hminor K⟩)

namespace MinorArcs

open GoldbachVaughan
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private noncomputable def phase (θ : ℝ) : ℂ := Complex.exp (((2*Real.pi*θ:ℝ):ℂ)*Complex.I)

private theorem norm_phase (θ : ℝ) : ‖phase θ‖=1 := Complex.norm_exp_ofReal_mul_I _

private theorem phase_add (θ β : ℝ) : phase (θ+β)=phase θ * phase β := by
  unfold phase
  rw [←Complex.exp_add]
  congr 1
  push_cast; ring

private theorem phase_nat_mul (n : ℕ) (θ : ℝ) : phase ((n:ℝ)*θ)=(phase θ)^n := by
  unfold phase
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast; ring

private theorem phase_int (a : ℤ) : phase (a:ℝ)=1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  push_cast
  ring

private theorem phase_from_arg (z : ℂ) (hz : ‖z‖=1) :
    phase (z.arg/(2*Real.pi)) = z := by
  have hp := Real.pi_ne_zero
  have he : 2*Real.pi*(z.arg/(2*Real.pi)) = z.arg := by field_simp
  simpa only [phase,he,hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z

private theorem phase_chord (θ β : ℝ) : ‖phase θ - phase β‖ ≤ 2*Real.pi*|θ-β| := by
  have he : phase θ-phase β = (phase (θ-β)-1)*phase β := by
    rw [sub_mul,←phase_add,sub_add_cancel,one_mul]
  rw [he,norm_mul,norm_phase,mul_one]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*(θ-β))
  simpa only [phase,mul_comm Complex.I,Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos,
    abs_of_pos (by norm_num : (0:ℝ)<2)] using h

private theorem geometric_bound {X H d J : ℕ} (hX : 2≤X) (hd : 0<d)
    (hsize : (d:ℝ) ≤ (Real.log X)^23) (θ : ℝ) (hoff : ¬ RationalArcs.onMajorArc X H J (phase θ))
    (n : ℕ) :
    ‖∑ j ∈ range n, Complex.exp (((2*Real.pi*(j:ℝ)*((d:ℝ)*θ):ℝ):ℂ)*Complex.I)‖ ≤
      Real.pi * H/(Real.log X)^J := by
  let a := round ((d:ℝ)*θ)
  let β := (a:ℝ)/(d:ℝ)
  let v := |(d:ℝ)*θ-(a:ℝ)|
  have hdpos : 0<(d:ℝ) := by exact_mod_cast hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hp : (phase β)^d = 1 := by
    rw [←phase_nat_mul,show (d:ℝ)*β = (a:ℝ) by dsimp [β]; field_simp,phase_int]
  have hsep : (Real.log X)^J < (H:ℝ)*‖phase θ-phase β‖ := lt_of_not_ge
    (fun hh => hoff ⟨phase β,norm_phase β,⟨d,hd,hsize,hp⟩,hh⟩)
  have hdist : |θ-β|≤v := by
    have he : θ-β = ((d:ℝ)*θ-(a:ℝ))/(d:ℝ) := by dsimp only [β]; field_simp
    rw [he,abs_div,abs_of_pos hdpos]
    exact div_le_self (abs_nonneg _) hd1
  have hyes : (Real.log X)^J < (H:ℝ)*(2*Real.pi*v) := hsep.trans_le
    (mul_le_mul_of_nonneg_left ((phase_chord θ β).trans
      (mul_le_mul_of_nonneg_left hdist (by positivity))) (Nat.cast_nonneg H))
  have hlog : 0<Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1<X))
  have hv : 0<v := by
    apply lt_of_le_of_ne (abs_nonneg _)
    intro he
    change 0=v at he
    rw [←he,mul_zero,mul_zero] at hyes
    exact (not_lt_of_ge (pow_nonneg hlog.le _)) hyes
  apply (goldbach_geometric_sum_le_inv_twice_round_distance ((d:ℝ)*θ) n hv).trans
  change 1/(2*v) ≤ Real.pi*H/(Real.log X)^J
  apply (div_le_div_iff₀ (by positivity) (pow_pos hlog _)).mpr
  linarith only [hyes.le]

private theorem inner_phase (θ : ℝ) (d j : ℕ) : ((phase θ)^d)^j =
    Complex.exp (((2*Real.pi*(j:ℝ)*((d:ℝ)*θ):ℝ):ℂ)*Complex.I) := by
  rw [←phase_nat_mul,←phase_nat_mul]
  simp only [phase,mul_assoc]

private theorem power_convolution (n U : ℕ) (a b : ArithmeticFunction ℝ) (z : ℂ)
    (hs : ∀ d>U, a d=0) :
    (∑ k ∈ range (n+1), ((a*b) k : ℂ)*z^k) =
      ∑ d ∈ Icc 1 U, (a d : ℂ)*∑ j ∈ Icc 1 (n/d), (b j:ℂ)*(z^d)^j := by
  have hh := finite_dirichlet_exponential n U a b 1 (fun y : ℝ => z^⌊y⌋₊) hs
  simp only [mul_one,←Nat.cast_mul,Nat.floor_natCast] at hh
  rw [hh]
  apply sum_congr rfl
  intro d _
  apply congrArg (fun c : ℂ => (a d:ℂ)*c)
  apply sum_congr rfl
  intro j _
  rw [←pow_mul,Nat.mul_comm j d]

private theorem log_mono_nat {m n : ℕ} (h : m≤n) : Real.log (m:ℝ) ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos m with he | hp
  · simpa [he] using Real.log_natCast_nonneg n
  · exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast h)

noncomputable def cutoffU (X : ℕ) : ℕ := ⌊(Real.log X)^10⌋₊

noncomputable def firstTerm (U : ℕ) : ArithmeticFunction ℝ :=
  low U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log

noncomputable def secondTerm (U : ℕ) : ArithmeticFunction ℝ :=
  low U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * low U ArithmeticFunction.vonMangoldt *
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

noncomputable def bilinearTerm (U : ℕ) : ArithmeticFunction ℝ :=
  high U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
    high U ArithmeticFunction.vonMangoldt

private noncomputable def initialSum (a : ArithmeticFunction ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ range (n+1), (a k:ℂ)*z^k

private noncomputable def intervalSum (a : ArithmeticFunction ℝ) (x t : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Ioc x (x+t), (a k:ℂ)*z^k

private theorem type_I_initial {X H J U n : ℕ} (hX : 3≤X) (hn : n≤3*X)
    (huX : U^2≤X) (huq : ((U^2:ℕ):ℝ) ≤ (Real.log X)^23)
    (z : ℂ) (hz : ‖z‖=1) (hoff : ¬RationalArcs.onMajorArc X H J z) :
    let B := Real.pi*H/(Real.log X)^J
    ‖initialSum (firstTerm U) n z‖ ≤ (U:ℝ)*(4*Real.log X*B) ∧
      ‖initialSum (secondTerm U) n z‖ ≤ ((U^2:ℕ):ℝ)*(Real.log X*B) := by
  let θ := z.arg/(2*Real.pi)
  have hθ : phase θ = z := phase_from_arg z hz
  let B := Real.pi*H/(Real.log X)^J
  have hlog : 0<Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1<X))
  have hB : 0≤B := by dsimp [B]; positivity
  have hlogN : Real.log (n:ℝ) ≤ 2*Real.log X := by
    have h := log_mono_nat hn
    have hpos : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hpos.ne'] at h
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hX : (3:ℝ)≤X)]
  have hgeo (d : ℕ) (hd : 0<d) (hu : d≤U^2) := geometric_bound (by omega : 2≤X) hd
    ((Nat.cast_le.mpr hu).trans huq) θ (by rwa [hθ])
  let a := low U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  have ha : ∀ d>U, a d=0 := fun d hd => by simp [a,low,not_le.mpr hd]
  let b := a * low U ArithmeticFunction.vonMangoldt
  have hb : ∀ d>U^2, b d=0 := typeI_coeff_zero_above_square U
  constructor
  · change ‖∑ k ∈ range (n+1), ((a*ArithmeticFunction.log) k : ℂ)*z^k‖ ≤ (U:ℝ)*(4*Real.log X*B)
    rw [power_convolution n U _ _ z ha]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _d ∈ Icc 1 U, 4*Real.log X*B := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hd1,hdu⟩ := mem_Icc.mp hd
        have hdu2 : d ≤ U^2 := hdu.trans (by simpa [sq] using Nat.le_mul_self U)
        have hα : ‖(a d:ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real,Real.norm_eq_abs]
          change |if d≤U then ((ArithmeticFunction.moebius d : ℤ):ℝ) else 0| ≤ 1
          rw [ite_eq_left hdu]
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
        have hh := goldbach_log_exponential_prefix_bound ((d:ℝ)*θ) B (n/d) hB
          (fun k _ => hgeo d hd1 hdu2 k)
        have hl := (log_mono_nat (Nat.div_le_self n d)).trans hlogN
        rw [norm_mul]
        apply (mul_le_of_le_one_left (norm_nonneg _) hα).trans
        rw [←hθ]
        simp_rw [inner_phase,ArithmeticFunction.log_apply]
        exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hB)
      _ = _ := by simp
  · change ‖∑ k ∈ range (n+1), ((b*(ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k : ℂ)*z^k‖
      ≤ ((U^2:ℕ):ℝ)*(Real.log X*B)
    rw [power_convolution n (U^2) _ _ z hb]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _d ∈ Icc 1 (U^2), Real.log X*B := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hd1,hdu⟩ := mem_Icc.mp hd
        have hcoeff : ‖(b d:ℂ)‖ ≤ Real.log X := by
          rw [Complex.norm_real,Real.norm_eq_abs]
          exact (typeI_coeff_abs_le_log U d).trans (log_mono_nat (hdu.trans huX))
        have heq : (∑ j ∈ Icc 1 (n/d), (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) j):ℂ)*(z^d)^j) =
            ∑ j ∈ Icc 1 (n/d), Complex.exp (((2*Real.pi*(j:ℝ)*((d:ℝ)*θ):ℝ):ℂ)*Complex.I) := by
          apply sum_congr rfl
          intro j hj
          have hjp : j≠0 := (show 0<j from (mem_Icc.mp hj).1).ne'
          have hζ : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) j=1 := by
            simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hjp]
          rw [hζ,Complex.ofReal_one,one_mul,←hθ,inner_phase]
        rw [norm_mul,heq,goldbach_positive_exponential_prefix_norm]
        exact mul_le_mul hcoeff (hgeo d hd1 hdu (n/d)) (norm_nonneg _) hlog.le
      _ = _ := by simp

private theorem interval_sub_initial (a : ArithmeticFunction ℝ) (x t : ℕ) (z : ℂ) :
    intervalSum a x t z = initialSum a (x+t) z - initialSum a x z := by
  let f := fun n : ℕ => (a n:ℂ)*z^n
  have hs := sum_range_add_sum_Ico f (by omega : x+1 ≤ (x+t)+1)
  have hset : Ioc x (x+t) = Ico (x+1) ((x+t)+1) := by
    ext y
    simp only [mem_Ioc,mem_Ico]
    omega
  change (∑ k ∈ Ioc x (x+t), f k) = (∑ k ∈ range (x+t+1), f k) - ∑ k ∈ range (x+1), f k
  rw [hset,eq_sub_iff_add_eq,add_comm]
  exact hs

noncomputable def bilinearTwist (X x t : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ Ioc x (x+t), ((bilinearTerm (cutoffU X) m-cramerWeight X m : ℝ):ℂ)*z^m

private theorem vaughan_above {U m : ℕ} (h : U < m) :
    ArithmeticFunction.vonMangoldt m - bilinearTerm U m = firstTerm U m - secondTerm U m := by
  have hi := congrArg (fun f : ArithmeticFunction ℝ => f m) (vaughan_identity U)
  change ArithmeticFunction.vonMangoldt m = low U ArithmeticFunction.vonMangoldt m +
    firstTerm U m - secondTerm U m + bilinearTerm U m at hi
  have hl : low U ArithmeticFunction.vonMangoldt m = 0 := by simp [low,not_le.mpr h]
  rw [hl,zero_add] at hi
  linarith only [hi]

private theorem vaughan_window {X x t : ℕ} (hUx : cutoffU X≤x) (z : ℂ) :
    twistedError X x t z - bilinearTwist X x t z =
      intervalSum (firstTerm (cutoffU X)) x t z - intervalSum (secondTerm (cutoffU X)) x t z := by
  let U := cutoffU X
  unfold twistedError bilinearTwist intervalSum
  rw [←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  have hUm : U < m := hUx.trans_lt (mem_Ioc.mp hm).1
  rw [←sub_mul,←sub_mul,←Complex.ofReal_sub,←Complex.ofReal_sub]
  apply congrArg (fun w : ℂ => w * z^m)
  apply congrArg (fun u : ℝ => (u:ℂ))
  change (ArithmeticFunction.vonMangoldt m-cramerWeight X m)-(bilinearTerm U m-cramerWeight X m) =
    firstTerm U m-secondTerm U m
  linarith only [vaughan_above hUm]

/-- Both small-divisor terms are uniformly negligible off the established rational arcs. -/
theorem vaughan_typeI_saving (A : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ H J x t : ℕ, A+22 ≤ J → H≤X →
      x∈Ico X (2*X) → t≤H → ∀ z : ℂ, ‖z‖=1 → ¬RationalArcs.onMajorArc X H J z →
      ‖twistedError X x t z - bilinearTwist X x t z‖ ≤ H/(Real.log X)^A := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlog := (isLittleO_log_rpow_rpow_atTop (↑(20:ℕ):ℝ) (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [ht.eventually_ge_atTop 40,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlog,
    Filter.eventually_ge_atTop (3:ℕ)] with X hl hU hX
  intro H J x t hJ hHX hx htH z hz hoff
  let l := Real.log (X:ℝ)
  let U := cutoffU X
  let B := Real.pi*H/l^J
  change 40≤l at hl
  have hlp : 0<l := by linarith
  have hu : (U:ℝ) ≤ l^10 := Nat.floor_le (pow_nonneg hlp.le 10)
  have hu2 : ((U^2:ℕ):ℝ) ≤ l^20 := by
    simpa only [Nat.cast_pow,←pow_mul] using pow_le_pow_left₀ (Nat.cast_nonneg U) hu 2
  have hUX : U^2≤X := by
    have hh : l^20 ≤ (X:ℝ) := by
      simpa only [l,Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ)≤X),one_mul] using hU
    exact_mod_cast hu2.trans hh
  have huq : ((U^2:ℕ):ℝ) ≤ l^23 := hu2.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hUle : U ≤ U^2 := by simpa [sq] using Nat.le_mul_self U
  obtain ⟨hxl,hxu⟩ := mem_Ico.mp hx
  have h₁ := type_I_initial (H:=H) (J:=J) hX (by omega : x≤3*X) hUX huq z hz hoff
  have h₂ := type_I_initial (H:=H) (J:=J) hX (by omega : x+t≤3*X) hUX huq z hz hoff
  have hfirst : ‖intervalSum (firstTerm U) x t z‖ ≤ 2*((U:ℝ)*(4*l*B)) := by
    rw [interval_sub_initial]
    exact (norm_sub_le ..).trans ((add_le_add h₂.1 h₁.1).trans_eq (by ring))
  have hsecond : ‖intervalSum (secondTerm U) x t z‖ ≤ 2*((U^2:ℕ):ℝ)*(l*B) := by
    rw [interval_sub_initial]
    exact (norm_sub_le ..).trans ((add_le_add h₂.2 h₁.2).trans_eq (by ring))
  have hb : 0≤l*B := mul_nonneg hlp.le (by dsimp [B]; positivity)
  have hm := mul_le_mul_of_nonneg_right (by exact_mod_cast hUle : (U:ℝ) ≤ ((U^2:ℕ):ℝ)) hb
  have hconst : 10*Real.pi ≤ l := by linarith [Real.pi_le_four]
  have hscale : (10*Real.pi*((U^2:ℕ):ℝ)*l)*l^A ≤ l^J := by
    calc _ ≤ (l*l^20*l)*l^A :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
             (mul_le_mul hconst hu2 (Nat.cast_nonneg _) hlp.le) hlp.le) (pow_nonneg hlp.le _)
         _ = l^(A+22) := by rw [pow_add]; ring
         _ ≤ _ := pow_le_pow_right₀ (by linarith) hJ
  rw [vaughan_window (hUle.trans (hUX.trans hxl))]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 2*((U:ℝ)*(4*l*B)) + 2*((U^2:ℕ):ℝ)*(l*B) := add_le_add hfirst hsecond
    _ ≤ 10*((U^2:ℕ):ℝ)*l*B := by linarith
    _ = (10*Real.pi*((U^2:ℕ):ℝ)*l)*(H:ℝ)/l^J := by dsimp [B]; ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (pow_pos hlp _) (pow_pos hlp A)).mpr
      linarith only [mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg H)]

open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley

noncomputable def divisorModel (X n : ℕ) : ℝ := modelFactor (scalePrimes X) *
  truncation (scalePrimes X) (fun p => if p ∣ n then 1 else 0) (2*AffinePair.sieveRank X)

private theorem factor_scale_upper :
    ∀ᶠ X : ℕ in Filter.atTop, modelFactor (scalePrimes X) ≤ (Real.log X)^3 := by
  filter_upwards [modelWeight_upper,cutoff_bounds,Filter.eventually_ge_atTop (2:ℕ)] with X hupper hcut h2
  obtain ⟨_,hz,_⟩ := hcut X h2 le_rfl
  have hp (p : ℕ) (h : p∈scalePrimes X) := ((mem_scalePrimes X p).mp h).1
  have hone : ∀ p ∈ scalePrimes X, ¬p ∣ 1 := fun p h => (hp p h).not_dvd_one
  simpa only [modelWeight,ite_eq_left hone] using hupper (scalePrimes X) hp
    (fun p h => (mem_range.mp (mem_filter.mp h).1).le.trans hz) 1

private theorem model_majorizes (X n : ℕ) : cramerWeight X n ≤ divisorModel X n := by
  let P := scalePrimes X
  let w := fun p : ℕ => if p ∣ n then (1:ℝ) else 0
  let k := AffinePair.sieveRank X
  have hF : 0 ≤ modelFactor P :=
    zero_le_one.trans (one_le_factor P (fun p h => ((mem_scalePrimes X p).mp h).1))
  have hprod : (∏ p ∈ P,(1-w p)) = if ∀ p∈P, ¬p∣n then 1 else 0 := by
    have hw (p : ℕ) : 1-w p = if ¬p ∣ n then 1 else 0 := by by_cases h : p ∣ n <;> simp [w,h]
    simp_rw [hw]
    exact AffinePair.indicator_product P _
  have hh := (bonferroni P w (fun p _ => by by_cases h : p ∣ n <;> simp [w,h]) (2*k)).1
  rw [show (-1:ℝ)^(2*k)=1 by simp [pow_mul],one_mul,hprod] at hh
  rw [←model_eq_cramer]
  have heq : modelWeight P n = modelFactor P * (if ∀ p ∈ P, ¬p ∣ n then (1:ℝ) else 0) := by
    by_cases h : ∀ p∈P, ¬p∣n <;> simp [modelWeight,h]
  exact heq.le.trans (mul_le_mul_of_nonneg_left (sub_nonneg.mp hh) hF)

/-- The upper divisor polynomial uniformly replaces the rough-number model in twisted subintervals. -/
theorem divisor_model_approximation (A : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ x H : ℕ, (X:ℝ)^(1/3:ℝ) ≤ H → ∀ t ≤ H, ∀ z : ℂ, ‖z‖=1 →
      ‖∑ n ∈ Ioc x (x+t), ((divisorModel X n-cramerWeight X n : ℝ):ℂ)*z^n‖ ≤ H/(Real.log X)^A := by
  filter_upwards [AffinePair.eventual_sieve_errors (A+3),factor_scale_upper,cutoff_bounds,
    Filter.eventually_ge_atTop (2:ℕ)] with X hcount hF hcut hX
  intro x H hH t ht z hz
  let P := scalePrimes X
  let r := AffinePair.sieveRank X
  let V := modelFactor P
  have hlog := Real.log_pos (by exact_mod_cast (by omega : 1<X) : (1:ℝ)<X)
  have hP (p : ℕ) (h : p∈P) := ((mem_scalePrimes X p).mp h).1
  obtain ⟨hz₁,hzX,hzlog⟩ := hcut X hX le_rfl
  have he := (hcount identityLine P (cutoff X) (x+1) H
    (fun p h => (identity_roots (hP p h)).le.trans (by norm_num)) hP
    (fun p h => (mem_range.mp (mem_filter.mp h).1).le) hz₁ hzX hzlog hH).2
  have hsn : 0≤V := zero_le_one.trans (one_le_factor P hP)
  have hI : Ioc x (x+H)=Ico (x+1) (x+1+H) := by ext n; simp only [mem_Ioc,mem_Ico]; omega
  have htSum : ∑ n ∈ Ioc x (x+H), divisorModel X n =
      V*identityLine.truncatedCount P (x+1) H (2*r) := by
    rw [AffinePair.truncatedCount_sum,hI,mul_sum]
    apply sum_congr rfl
    intro n _
    simp only [identity_hit]
    rfl
  have hmass : (∑ n ∈ Ioc x (x+H), (divisorModel X n-cramerWeight X n)) ≤ H/(Real.log X)^A := by
    rw [sum_sub_distrib,htSum]
    simp_rw [←model_eq_cramer]
    rw [model_mass_eq]
    change V*_ - _*V ≤ _
    have hb := mul_le_mul_of_nonneg_left he hsn
    calc _ = V*(identityLine.truncatedCount P (x+1) H (2*r) - (identityLine.survivors P (x+1) H).card) := by ring
         _ ≤ _ := hb
         _ ≤ (Real.log X)^3*((H:ℝ)/(Real.log X)^(A+3)) :=
           mul_le_mul_of_nonneg_right hF (by positivity)
         _ = _ := by rw [pow_add]; field_simp
  apply (norm_sum_le ..).trans
  calc
    _ = ∑ n ∈ Ioc x (x+t), (divisorModel X n-cramerWeight X n) := by
      apply sum_congr rfl
      intro n _
      rw [norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
        (sub_nonneg.mpr (model_majorizes X n))]
    _ ≤ ∑ n ∈ Ioc x (x+H), (divisorModel X n-cramerWeight X n) :=
      sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl (by omega))
        (fun n _ _ => sub_nonneg.mpr (model_majorizes X n))
    _ ≤ _ := hmass

private theorem model_expansion (X n : ℕ) :
    divisorModel X n = modelFactor (scalePrimes X) *
      ∑ S ∈ smallSubsets (scalePrimes X) (2*AffinePair.sieveRank X),
        (-1:ℝ)^S.card * (if (∏ p ∈ S,p) ∣ n then 1 else 0) := by
  unfold divisorModel
  rw [truncation_eq_smallSubsets]
  congr 1
  apply sum_congr rfl
  intro S hS
  have hsub := mem_powerset.mp (mem_filter.mp hS).1
  have hp (p : ℕ) (h : p∈S) := ((mem_scalePrimes X p).mp (hsub h)).1
  rw [AffinePair.indicator_product]
  congr 1
  have he := identityLine.hits_iff S hp n
  simp only [identity_hit] at he
  by_cases h : (∏ p ∈ S,p) ∣ n
  · simp only [ite_eq_left h,ite_eq_left (he.mpr h)]
  · simp only [ite_eq_right h,ite_eq_right (fun hall => h (he.mp hall))]

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337

private theorem multiples_geometric {x t H d : ℕ} (hd : 0<d) (hdH : d≤H) (ht : t≤H) (θ : ℝ) :
    ‖∑ n ∈ (Ioc x (x+t)).filter (fun n => d ∣ n), (phase θ)^n‖ ≤
      RationalPhaseSpacing.truncatedInv ((2*H : ℕ)/ (d:ℝ)) (RationalPhaseSpacing.intDistance (θ*d)) := by
  let : NeZero d := ⟨hd.ne'⟩
  let s := RationalArcs.apStart d 0 x
  let k := RationalArcs.apLength d 0 x t
  have heq : (Ioc x (x+t)).filter (fun n => d ∣ n) =
      (Ioc x (x+t)).filter (fun n : ℕ => (n:ZMod d)=0) :=
    filter_congr (fun n _ => (ZMod.natCast_eq_zero_iff n d).symm)
  have hr := RationalArcs.progression_sum (x:=x) (H:=t) (0:ZMod d) (by simp) (fun n => (phase θ)^n)
  have hsum : (∑ n ∈ (Ioc x (x+t)).filter (fun n => d ∣ n), (phase θ)^n) =
      ∑ j ∈ range k, RealPhase.phase ((θ*d)*((s:ℝ)+j)+0) := by
    rw [heq,hr,ZMod.val_zero]
    change (∑ j ∈ Ico s (s+k), (phase θ)^(0+d*j)) = _
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    apply sum_congr rfl
    intro j _
    rw [Nat.zero_add,←phase_nat_mul]
    simp only [phase,RealPhase.phase,Nat.cast_mul,Nat.cast_add]
    congr 1
    push_cast; ring
  have hk := (RationalArcs.progression_length_bounds (q:=d) (r:=0) (x:=x) (H:=t) hd (Nat.zero_le _)).2
  have hm : k*d ≤ 2*H := by
    change d*k ≤ t+d at hk
    rw [Nat.mul_comm]
    omega
  have hkr : (k:ℝ) ≤ ((2*H:ℕ):ℝ)/d :=
    (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr (by exact_mod_cast hm)
  rw [hsum]
  exact (RealPhase.norm_sum_shift_phase_le_envelope (θ*d) 0 s k).trans
    (RealTypeI.geometric_envelope_le_truncated_real _ _ _ hkr)

/-- The sum of the geometric interval bounds over the divisor support. -/
theorem sum_multiples_geometric {x t H D : ℕ} (ht : t≤H) (hD : D≤H)
    (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0<q) (hc : IsCoprime a (q:ℤ))
    (happrox : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    (∑ d ∈ Ioc 0 D, ‖∑ n ∈ (Ioc x (x+t)).filter (fun n => d ∣ n), (phase θ)^n‖) ≤
      RealTypeI.hyperbolicCost (2*(H:ℝ)) D q := by
  have hh := VaughanHyperbolic.sum_variable_reciprocal_Ioc_le θ a q hq hc happrox (2*H) D
  apply le_trans _ (by exact_mod_cast hh)
  exact sum_le_sum fun d hd => multiples_geometric (mem_Ioc.mp hd).1 ((mem_Ioc.mp hd).2.trans hD) ht θ

private theorem divisor_model_twist (X : ℕ) (I : Finset ℕ) (z : ℂ) :
    ∑ n ∈ I, (divisorModel X n:ℂ)*z^n =
    (modelFactor (scalePrimes X):ℂ) * ∑ S ∈ smallSubsets (scalePrimes X) (2*AffinePair.sieveRank X),
      (-1:ℂ)^S.card * ∑ n ∈ I.filter (fun m => (∏ p ∈ S,p) ∣ m), z^n := by
  let U := smallSubsets (scalePrimes X) (2*AffinePair.sieveRank X)
  let d := fun S : Finset ℕ => ∏ p ∈ S,p
  let F := modelFactor (scalePrimes X)
  let term := fun S n => if d S ∣ n then (-1:ℂ)^S.card*z^n else 0
  have hterm (n : ℕ) : (divisorModel X n:ℂ)*z^n = (F:ℂ)*∑ S ∈ U, term S n := by
    rw [model_expansion,Complex.ofReal_mul,Complex.ofReal_sum,mul_assoc,sum_mul]
    apply congrArg (fun r : ℂ => (F:ℂ)*r)
    apply sum_congr rfl
    intro S _
    by_cases h : d S ∣ n
    · change ↑((-1:ℝ)^S.card*(if d S ∣ n then 1 else 0))*z^n = _
      simp [term,h]
    · change ↑((-1:ℝ)^S.card*(if d S ∣ n then 1 else 0))*z^n = _
      simp [term,h]
  calc
    _ = ∑ n ∈ I, (F:ℂ)*∑ S ∈ U,term S n := sum_congr rfl (fun n _ => hterm n)
    _ = (F:ℂ)*∑ S ∈ U, ∑ n ∈ I, term S n := by rw [←mul_sum,sum_comm]
    _ = _ := by
      apply congrArg (fun r : ℂ => (F:ℂ)*r)
      apply sum_congr rfl
      intro S _
      simp only [term,d,mul_sum,sum_filter,mul_ite,mul_zero]

theorem divisor_model_cost {X x t H : ℕ} (ht : t≤H)
    (hD : (cutoff X)^(2*AffinePair.sieveRank X) ≤ H)
    (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0<q) (hc : IsCoprime a (q:ℤ))
    (happrox : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    ‖∑ n ∈ Ioc x (x+t), (divisorModel X n:ℂ)*(phase θ)^n‖ ≤ modelFactor (scalePrimes X) *
      RealTypeI.hyperbolicCost (2*(H:ℝ)) ((cutoff X)^(2*AffinePair.sieveRank X)) q := by
  let P := scalePrimes X
  let z := cutoff X
  let r := 2*AffinePair.sieveRank X
  let D := z^r
  let U := smallSubsets P r
  let d := fun S : Finset ℕ => ∏ p ∈ S,p
  let v := fun d : ℕ => ‖∑ n ∈ (Ioc x (x+t)).filter (fun m => d ∣ m), (phase θ)^n‖
  have hz : 1≤z := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hP (p : ℕ) (hp : p∈P) := ((mem_scalePrimes X p).mp hp).1
  have hmax (p : ℕ) (hp : p∈P) : p≤z := (mem_range.mp (mem_filter.mp hp).1).le
  have hpS {S : Finset ℕ} (hS : S∈U) : ∀ p∈S, p.Prime :=
    fun p h => hP p ((mem_powerset.mp (mem_filter.mp hS).1) h)
  have hinj : Set.InjOn d (↑U : Set (Finset ℕ)) := by
    intro S hS T hT he
    have h := congrArg Nat.primeFactors he
    simpa only [d,Nat.primeFactors_prod (hpS hS),Nat.primeFactors_prod (hpS hT)] using h
  have hsubset : U.image d ⊆ Ioc 0 D := by
    intro k hk
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hk
    exact mem_Ioc.mpr ⟨prod_pos (fun p hp => (hpS hS p hp).pos),
      AffinePair.subsets_modulus_bound hz hmax hS⟩
  have hsum : (∑ S ∈ U, v (d S)) ≤ ∑ j ∈ Ioc 0 D, v j :=
    sum_le_sum_of_injOn d hinj hsubset (fun _ _ => le_rfl) (fun _ _ _ => norm_nonneg _)
  have hpos : 0 ≤ modelFactor P := zero_le_one.trans (one_le_factor P hP)
  rw [divisor_model_twist,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpos]
  apply mul_le_mul_of_nonneg_left _ hpos
  apply (norm_sum_le ..).trans
  calc
    _ = ∑ S ∈ U, v (d S) := by
      apply sum_congr rfl
      intro S _
      simp [v,d,norm_pow]
    _ ≤ _ := hsum.trans (sum_multiples_geometric ht hD θ a q hq hc happrox)

/-- A generalized rational arc permits a specified power for the denominator as well as the width. -/
def nearRational (X H K J : ℕ) (z : ℂ) : Prop :=
  ∃ q : ℕ, 0<q ∧ (q:ℝ) ≤ (Real.log X)^K ∧
    ∃ w : ℂ, ‖w‖=1 ∧ w^q=1 ∧ (H:ℝ)*‖z-w‖ ≤ (Real.log X)^J

private theorem near_iff_major {X H b J : ℕ} {z : ℂ} :
    nearRational X H b J z ↔ RationalArcs.onMajorArc X H J z b := by
  constructor
  · rintro ⟨q,hq,hsize,w,hw,hper,hclose⟩
    exact ⟨w,hw,⟨q,hq,hsize,hper⟩,hclose⟩
  · rintro ⟨w,hw,⟨q,hq,hsize,hper⟩,hclose⟩
    exact ⟨q,hq,hsize,w,hw,hper,hclose⟩

private theorem near_mono {X H b c i j : ℕ} {z : ℂ} (hl : 1≤Real.log X)
    (hb : b≤c) (hi : i≤j) : nearRational X H b i z → nearRational X H c j z := by
  rintro ⟨q,hq,hsize,w,hw,hper,hclose⟩
  exact ⟨q,hq,hsize.trans (pow_le_pow_right₀ hl hb),w,hw,hper,hclose.trans (pow_le_pow_right₀ hl hi)⟩

private theorem reduced_approximant (K : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ, (X:ℝ)^(1/3:ℝ) ≤ H → ∀ θ : ℝ,
      ¬nearRational X H K (K+1) (phase θ) →
      ∃ a : ℤ, ∃ q : ℕ, 0<q ∧ IsCoprime a (q:ℤ) ∧ |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 ∧
        (Real.log X)^K < q ∧ (q:ℝ) ≤ H/(Real.log X)^K := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ht := Real.tendsto_log_atTop.comp hn
  have hs := (isLittleO_log_rpow_rpow_atTop (K:ℝ) (by norm_num : (0:ℝ)<1/3)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [hn.eventually hs, ht.eventually_ge_atTop (2*Real.pi)] with X hscale hlog
  intro H hH θ hoff
  let l := Real.log (X:ℝ)
  change 2*Real.pi ≤ l at hlog
  have hl : 0<l := by linarith [Real.pi_pos]
  have hLpow : 0<l^K := pow_pos hl _
  have hbudget : l^K ≤ (X:ℝ)^(1/3:ℝ) := by
    simpa only [l,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _),one_mul] using hscale
  let M := ⌊(H:ℝ)/l^K⌋₊
  have hM : 0<M := (Nat.le_floor (by simpa using ((one_le_div hLpow).mpr (hbudget.trans hH))))
  obtain ⟨u,hu,hden⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hM
  let q := u.den
  let a := u.num
  have hq : 0<q := u.pos
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hcop : IsCoprime a (q:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,q] using u.reduced)
  have hnear : |θ - (a:ℝ)/q| ≤ 1/(((M:ℝ)+1)*q) := by simpa only [Rat.cast_def] using hu
  have hmax : (q:ℝ) ≤ H/l^K := (Nat.cast_le.mpr hden).trans (Nat.floor_le (by positivity))
  have hMq : (q:ℝ) ≤ M+1 := by exact_mod_cast hden.trans (Nat.le_succ M)
  have hacc : |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 := by
    apply hnear.trans
    apply one_div_le_one_div_of_le (pow_pos hqR _)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hMq hqR.le
  refine ⟨a,q,hq,hcop,hacc,lt_of_not_ge (fun hsmall => hoff ?_),hmax⟩
  let β := (a:ℝ)/q
  refine ⟨q,hq,hsmall,phase β,norm_phase _,?_,?_⟩
  · rw [←phase_nat_mul,show (q:ℝ)*β=(a:ℝ) by dsimp [β]; field_simp,phase_int]
  · have hMpos : 0<(M:ℝ)+1 := by positivity
    have hfloor : (H:ℝ)/l^K < M+1 := Nat.lt_floor_add_one _
    have hfloor' := (div_lt_iff₀ hLpow).mp hfloor
    have hshort : (H:ℝ)/((M:ℝ)+1) ≤ l^K := (div_le_iff₀ hMpos).mpr
      (by linarith only [hfloor'])
    have hsmall' : |θ-β| ≤ 1/((M:ℝ)+1) :=
      hnear.trans (one_div_le_one_div_of_le hMpos (le_mul_of_one_le_right hMpos.le hq1))
    calc
      _ ≤ (H:ℝ)*(2*Real.pi*|θ-β|) := mul_le_mul_of_nonneg_left (phase_chord θ β) (Nat.cast_nonneg _)
      _ ≤ (H:ℝ)*(2*Real.pi*(1/((M:ℝ)+1))) := by gcongr
      _ = (2*Real.pi)*((H:ℝ)/((M:ℝ)+1)) := by ring
      _ ≤ l*l^K := mul_le_mul hlog hshort (div_nonneg (Nat.cast_nonneg H) hMpos.le) hl.le
      _ = l^(K+1) := by rw [pow_succ,mul_comm]

private theorem divisor_support_budget (B : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (((cutoff X)^(2*AffinePair.sieveRank X):ℕ):ℝ) * (Real.log X)^B ≤ (X:ℝ)^(1/3:ℝ) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hs := (isLittleO_log_rpow_rpow_atTop (B:ℝ) (by norm_num : (0:ℝ)<1/6)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [hn.eventually hs,AffinePair.rounding_bound,cutoff_bounds,
    Filter.eventually_ge_atTop (2:ℕ)] with X hscale hround hcut hX
  let z := cutoff X
  let r := 2*AffinePair.sieveRank X
  have hXp : 0<(X:ℝ) := by exact_mod_cast (by omega : 0<X)
  obtain ⟨hz,_,hlog⟩ := hcut X hX le_rfl
  have hz1 : (1:ℝ)≤z := by exact_mod_cast hz
  have hzpow : (1:ℝ)≤(z:ℝ)^(r+1) := one_le_pow₀ hz1
  have hD : (z:ℝ)^r ≤ (X:ℝ)^(1/6:ℝ) := calc
    _ ≤ (z:ℝ)^(r+1) := pow_le_pow_right₀ hz1 (Nat.le_succ _)
    _ ≤ ((z:ℝ)^(r+1))^2 := by rw [sq]; exact le_mul_of_one_le_right (by positivity) hzpow
    _ ≤ _ := hround z hz hlog
  have hB : (Real.log X)^B ≤ (X:ℝ)^(1/6:ℝ) := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _),one_mul] using hscale
  rw [Nat.cast_pow]
  calc
    _ ≤ (X:ℝ)^(1/6:ℝ)*(X:ℝ)^(1/6:ℝ) :=
      mul_le_mul hD hB (pow_nonneg (Real.log_natCast_nonneg X) _) (Real.rpow_nonneg hXp.le _)
    _ = _ := by rw [←Real.rpow_add hXp]; norm_num

private theorem hyperbolic_short_bound {X H D q B : ℕ} (hl : 2≤Real.log X) (hHX : H≤X)
    (hq : 0<q) (hD : (D:ℝ)≤H/(Real.log X)^B)
    (hlo : (Real.log X)^B≤q) (hhi : (q:ℝ)≤H/(Real.log X)^B) :
    RealTypeI.hyperbolicCost (2*(H:ℝ)) D q ≤ 72*((H:ℝ)/(Real.log X)^B)*Real.log X := by
  let l := Real.log (X:ℝ)
  let R := (H:ℝ)/l^B
  change 2≤l at hl
  have hl1 : 1≤l := by linarith
  have hlp : 0<l := by linarith
  have hR : 0≤R := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hlp.le _)
  have hRH : R≤(H:ℝ) := div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hl1)
  have hRX := hRH.trans (Nat.cast_le.mpr hHX : (H:ℝ)≤X)
  have hqpos : 0<(q:ℝ) := by exact_mod_cast hq
  have hX1 : (1:ℝ)≤X := (show (1:ℝ)≤q by exact_mod_cast hq).trans (hhi.trans hRX)
  have hXp : 0<(X:ℝ) := by linarith
  have hlog : 1+Real.log (2*(X:ℝ)) ≤ 3*l := by
    rw [Real.log_mul (by norm_num) hXp.ne']
    change 1+(Real.log 2+l)≤3*l
    linarith [Real.log_two_lt_d9]
  have hlogq : 1+Real.log (2*(q:ℝ)) ≤ 3*l := by
    apply le_trans _ hlog
    apply add_le_add_right
    exact Real.log_le_log (by positivity) (by linarith only [hhi.trans hRX])
  have hlogD : 1+Real.log ((D:ℝ)+1) ≤ 3*l := by
    apply le_trans _ hlog
    apply add_le_add_right
    exact Real.log_le_log (by positivity) (by linarith only [hD.trans hRX,hX1])
  have hquot : (H:ℝ)/q≤R := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hlp _) hlo
  have hfirst : 8*((D:ℝ)+q)≤16*R := by linarith only [hD,hhi]
  have hsecond : 4*(2*(H:ℝ))/q≤8*R := calc
    _ = 8*((H:ℝ)/q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hquot (by norm_num)
  unfold RealTypeI.hyperbolicCost
  calc
    _ ≤ (16*R)*(3*l)+(8*R)*(3*l) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hlogq (by positivity) |>.trans
          (mul_le_mul_of_nonneg_right hfirst (by positivity))
      · exact mul_le_mul_of_nonneg_left hlogD (by positivity) |>.trans
          (mul_le_mul_of_nonneg_right hsecond (by positivity))
    _ = _ := by ring

/-- Off all sufficiently small rational denominators the rough-number model itself has cancellation. -/
theorem cramer_deep_minor (A : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ, (X:ℝ)^(1/3:ℝ) ≤ H → H≤X →
      ∀ x t : ℕ, t≤H → ∀ z : ℂ, ‖z‖=1 → ¬nearRational X H (A+6) (A+7) z →
        ‖∑ n ∈ Ioc x (x+t), (cramerWeight X n:ℂ)*z^n‖ ≤ H/(Real.log X)^A := by
  let K := A+1
  let B := A+6
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [divisor_model_approximation K,divisor_support_budget B,reduced_approximant B,
    factor_scale_upper,ht.eventually_ge_atTop 72] with X herr hsupp hrat hfac hl
  intro H hlo hHX x t htH z hz hoff
  let l := Real.log (X:ℝ)
  let R := (H:ℝ)/l^B
  let D := (cutoff X)^(2*AffinePair.sieveRank X)
  change 72≤l at hl
  have hlp : 0<l := by linarith
  have hR : 0≤R := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hlp.le _)
  have hDR : (D:ℝ)≤R := (le_div_iff₀ (pow_pos hlp _)).mpr (hsupp.trans hlo)
  have hDH : D≤H := by exact_mod_cast hDR.trans (div_le_self (Nat.cast_nonneg H) (one_le_pow₀ (by linarith : 1≤l)))
  let θ := z.arg/(2*Real.pi)
  have hzθ : phase θ=z := phase_from_arg z hz
  obtain ⟨a,q,hq,hcop,hacc,hden,hsize⟩ := hrat H hlo θ (by rw [hzθ]; exact hoff)
  have hcost := hyperbolic_short_bound (X:=X) (by change 2≤l; linarith) hHX hq hDR hden.le hsize
  have hmodel := divisor_model_cost (X:=X) (x:=x) htH hDH θ a q hq hcop hacc
  rw [hzθ] at hmodel
  have hnF : 0 ≤ modelFactor (scalePrimes X) := zero_le_one.trans
    (one_le_factor _ (fun p hp => ((mem_scalePrimes X p).mp hp).1))
  have hM : ‖∑ n ∈ Ioc x (x+t), (divisorModel X n:ℂ)*z^n‖ ≤ (H:ℝ)/l^K := by
    apply hmodel.trans
    calc
      _ ≤ modelFactor (scalePrimes X)*(72*R*l) := mul_le_mul_of_nonneg_left hcost hnF
      _ ≤ l^3*(72*R*l) := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = ((H:ℝ)/l^K)*(72/l) := by
        change l^3*(72*((H:ℝ)/l^(K+5))*l) = _
        rw [pow_add]; field_simp [hlp.ne']
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hlp).mpr hl)
  let m := ∑ n ∈ Ioc x (x+t), (divisorModel X n:ℂ)*z^n
  let e := ∑ n ∈ Ioc x (x+t), ((divisorModel X n-cramerWeight X n:ℝ):ℂ)*z^n
  have he := herr x H hlo t htH z hz
  have hid : (∑ n ∈ Ioc x (x+t), (cramerWeight X n:ℂ)*z^n) = m-e := by
    simp only [m,e,Complex.ofReal_sub,sub_mul,sum_sub_distrib,sub_sub_cancel]
  rw [hid]
  calc
    _ ≤ _ := norm_sub_le m e
    _ ≤ (H:ℝ)/l^K+H/l^K := add_le_add hM he
    _ = ((H:ℝ)/l^A)*(2/l) := by dsimp only [K]; rw [pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hlp).mpr (by linarith))

private theorem window_convolution (a b : ArithmeticFunction ℝ) (D x t : ℕ) (z : ℂ)
    (hs : ∀ d>D, a d=0) :
    intervalSum (a*b) x t z = ∑ d ∈ Ioc 0 D, (a d:ℂ)*
      ∑ n ∈ (Ioc x (x+t)).filter (fun n => d ∣ n), (b (n/d):ℂ)*z^n := by
  let I := Ioc x (x+t)
  let J := Ioc 0 D
  let f := fun n d : ℕ => if d ∣ n then (a d:ℂ)*((b (n/d):ℂ)*z^n) else 0
  have hrow (n : ℕ) (hn : n∈I) : ((a*b) n:ℂ)*z^n = ∑ d ∈ J, f n d := by
    let T := J.filter (fun d => d ∣ n)
    have hn0 : n≠0 := (lt_of_le_of_lt (Nat.zero_le x) (mem_Ioc.mp hn).1).ne'
    have hsub : T ⊆ n.divisors := fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn0⟩
    have he : ∑ d ∈ T, a d * b (n/d) = ∑ d ∈ n.divisors, a d * b (n/d) := by
      apply sum_subset hsub
      intro d hd hnot
      have hpos := Nat.pos_of_mem_divisors hd
      have hfar : D < d := by
        by_contra! h
        exact hnot (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,h⟩,(Nat.mem_divisors.mp hd).1⟩)
      rw [hs d hfar,zero_mul]
    rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun i j => a i * b j),
      ←he,Complex.ofReal_sum,sum_mul]
    simp only [T,sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases hd : d ∣ n <;> simp [f,hd,mul_assoc]
  change (∑ n ∈ I, ((a*b) n:ℂ)*z^n) = _
  calc
    _ = ∑ n ∈ I, ∑ d ∈ J,f n d := sum_congr rfl hrow
    _ = ∑ d ∈ J, ∑ n ∈ I, f n d := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d _
      simp only [f,I,mul_sum,sum_filter,mul_ite,mul_zero]

private noncomputable def divisorEnvelope (H : ℕ) (θ : ℝ) (d : ℕ) : ℝ :=
  RationalPhaseSpacing.truncatedInv ((2*H:ℕ)/(d:ℝ)) (RationalPhaseSpacing.intDistance (θ*d))

private theorem divisorEnvelope_nonneg (H : ℕ) (θ : ℝ) (d : ℕ) : 0 ≤ divisorEnvelope H θ d :=
  RationalPhaseSpacing.truncatedInv_nonneg (by positivity) (RationalPhaseSpacing.intDistance_nonneg _)

private theorem window_range {E : Type*} [AddCommMonoid E] (x t : ℕ) (f : ℕ → E) :
    ∑ n ∈ Ioc x (x+t), f n = ∑ j ∈ range t, f (x+1+j) := by
  have he : Ioc x (x+t)=Ico (x+1) (x+1+t) := by ext n; simp only [mem_Ioc,mem_Ico]; omega
  rw [he,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]

private theorem monotone_cofactor_geometric {H x t d : ℕ} (hd : 0 < d) (hdH : d≤H) (ht : t≤H) (θ : ℝ)
    (F : ℕ→ℝ) (hF : Monotone F) (hF0 : ∀ n, 0≤F n) :
    ‖∑ n∈(Ioc x (x+t)).filter (fun m => d ∣ m), (F (n/d):ℂ)*(phase θ)^n‖ ≤
      2*F ((x+1+(t-1))/d)*divisorEnvelope H θ d := by
  let v := fun n : ℕ => if d ∣ n then (phase θ)^n else 0
  let a := fun j : ℕ => v (x+1+j)
  let w := fun j : ℕ => F ((x+1+j)/d)
  let C := divisorEnvelope H θ d
  have hC : 0≤C := divisorEnvelope_nonneg ..
  have hw : Monotone w := fun i j hij => hF (Nat.div_le_div_right (by omega))
  have hprefix (k : ℕ) (hk : k≤t) : ‖∑ j ∈ range k,a j‖ ≤ C := by
    change ‖∑ j ∈ range k,v (x+1+j)‖ ≤ C
    rw [←window_range x k v]
    have he : (∑ n ∈ Ioc x (x+k), v n) =
        ∑ n ∈ (Ioc x (x+k)).filter (fun m => d ∣ m), (phase θ)^n := by
      rw [sum_filter]
    rw [he]
    exact multiples_geometric hd hdH (hk.trans ht) θ
  have hAbel := goldbach_norm_weighted_prefix_le a w t C hw (fun j => hF0 ((x+1+j)/d)) hC hprefix
  have he : (∑ n ∈ (Ioc x (x+t)).filter (fun m => d ∣ m),
      (F (n/d):ℂ)*(phase θ)^n) = ∑ j ∈ range t, w j • a j := by
    rw [sum_filter,window_range]
    apply sum_congr rfl
    intro j _
    by_cases h : d ∣ x+1+j <;> simp [w,a,v,h,Complex.real_smul]
  rw [he]
  exact hAbel

private theorem cofactor_log_geometric {X H x t d : ℕ} (hX : 4≤X) (hx : x+1+t≤4*X)
    (hd : 0<d) (hdH : d≤H) (ht : t≤H) (θ : ℝ) :
    ‖∑ n ∈ (Ioc x (x+t)).filter (fun m => d ∣ m), (Real.log ((n/d:ℕ):ℝ):ℂ)*(phase θ)^n‖ ≤
      4*Real.log X*divisorEnvelope H θ d := by
  have hXpos : 0<(X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have hlog : Real.log (((x+1+(t-1))/d:ℕ):ℝ) ≤ 2*Real.log X := by
    have hh := log_mono_nat ((Nat.div_le_self (x+1+(t-1)) d).trans (by omega : x+1+(t-1) ≤ 4*X))
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hXpos.ne'] at hh
    change Real.log (((x+1+(t-1))/d:ℕ):ℝ) ≤ _
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<4) (by exact_mod_cast hX : (4:ℝ)≤X)]
  apply (monotone_cofactor_geometric hd hdH ht θ (fun n => Real.log (n:ℝ)) (fun _ _ h => log_mono_nat h) Real.log_natCast_nonneg).trans
  exact mul_le_mul_of_nonneg_right (by linarith) (divisorEnvelope_nonneg ..)

/-- The Vaughan divisor sums in a translated interval use its length in the geometry of numbers. -/
theorem translated_typeI_cost {X H x t U : ℕ} (hX : 4≤X) (hx : x+1+t≤4*X)
    (hU : U^2≤H) (hHX : H≤X) (ht : t≤H) (θ : ℝ) (a : ℤ) (q : ℕ)
    (hq : 0<q) (hc : IsCoprime a (q:ℤ)) (hacc : |θ-(a:ℝ)/q|≤1/(q:ℝ)^2) :
    ‖intervalSum (firstTerm U) x t (phase θ) - intervalSum (secondTerm U) x t (phase θ)‖ ≤
      5*Real.log X*RealTypeI.hyperbolicCost (2*(H:ℝ)) (U^2) q := by
  let J := Ioc 0 (U^2)
  let α := low U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  let β := α * low U ArithmeticFunction.vonMangoldt
  let Z := phase θ
  let I := Ioc x (x+t)
  let C := divisorEnvelope H θ
  let l := Real.log (X:ℝ)
  have hl : 0≤l := Real.log_natCast_nonneg _
  have hUU : U ≤ U^2 := by simpa [sq] using Nat.le_mul_self U
  have hα (d : ℕ) (hd : U^2<d) : α d=0 := by simp [α,low,not_le.mpr (hUU.trans_lt hd)]
  have hβ (d : ℕ) (hd : U^2<d) : β d=0 := typeI_coeff_zero_above_square U d hd
  have hα1 (d : ℕ) : ‖(α d:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    change |if d≤U then ((ArithmeticFunction.moebius d:ℤ):ℝ) else 0| ≤ 1
    by_cases h : d≤U
    · rw [ite_eq_left h]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
    · simp [h]
  have hbudget : (∑ d ∈ J, C d) ≤ RealTypeI.hyperbolicCost (2*(H:ℝ)) (U^2) q := by
    exact_mod_cast VaughanHyperbolic.sum_variable_reciprocal_Ioc_le θ a q hq hc hacc (2*H) (U^2)
  have hI : ‖intervalSum (firstTerm U) x t Z‖ ≤ 4*l * ∑ d ∈ J,C d := by
    rw [firstTerm,window_convolution _ _ (U^2) _ _ _ hα,mul_sum]
    apply (norm_sum_le ..).trans (sum_le_sum _)
    intro d hd
    obtain ⟨hdp,hdu⟩ := mem_Ioc.mp hd
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hα1 d)).trans
    simpa only [ArithmeticFunction.log_apply] using cofactor_log_geometric hX hx hdp (hdu.trans hU) ht θ
  have hII : ‖intervalSum (secondTerm U) x t Z‖ ≤ l * ∑ d ∈ J,C d := by
    rw [secondTerm,window_convolution _ _ (U^2) _ _ _ hβ,mul_sum]
    apply (norm_sum_le ..).trans (sum_le_sum _)
    intro d hd
    obtain ⟨hdp,hdu⟩ := mem_Ioc.mp hd
    have hcoef : ‖(β d:ℂ)‖≤l := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact (typeI_coeff_abs_le_log U d).trans (log_mono_nat (hdu.trans (hU.trans hHX)))
    have he : (∑ n ∈ I.filter (fun m => d ∣ m), (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) (n/d)):ℂ)*Z^n) =
        ∑ n ∈ I.filter (fun m => d ∣ m), Z^n := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hnI,hdn⟩ := mem_filter.mp hn
      have hnp : 0<n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hnI).1
      have hnd : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hnp hdn) hdp
      simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hnd.ne']
    rw [norm_mul,he]
    exact mul_le_mul hcoef (multiples_geometric hdp (hdu.trans hU) ht θ) (norm_nonneg _) hl
  calc
    _ ≤ _ := norm_sub_le ..
    _ ≤ 4*l*(∑ d ∈ J,C d) + l*(∑ d ∈ J,C d) := add_le_add hI hII
    _ = (5*l)*(∑ d ∈ J,C d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by positivity)

noncomputable def bareBilinear (U x t : ℕ) (z : ℂ) : ℂ := intervalSum (bilinearTerm U) x t z

private theorem bare_window {X x U : ℕ} (hU : U≤x) (t : ℕ) (z : ℂ) :
    twistedError X x t z - bareBilinear U x t z =
      (intervalSum (firstTerm U) x t z - intervalSum (secondTerm U) x t z) -
        ∑ n ∈ Ioc x (x+t), (cramerWeight X n:ℂ)*z^n := by
  have hId : intervalSum ArithmeticFunction.vonMangoldt x t z - bareBilinear U x t z =
      intervalSum (firstTerm U) x t z - intervalSum (secondTerm U) x t z := by
    unfold bareBilinear intervalSum
    rw [←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro m hm
    rw [←sub_mul,←sub_mul,←Complex.ofReal_sub,←Complex.ofReal_sub,vaughan_above (hU.trans_lt (mem_Ioc.mp hm).1)]
  rw [←hId]
  simp only [twistedError,intervalSum,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  abel

/-- The remaining sum has both Vaughan factors above any chosen cutoff up to the twelfth root. -/
theorem deep_vaughan_reduction (A : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ, (X:ℝ)^(1/3:ℝ) ≤ H → H≤X →
      ∀ U ≤ ⌊(X:ℝ)^(1/12:ℝ)⌋₊, ∀ x ∈ Ico X (2*X), ∀ t ≤ H, ∀ z : ℂ, ‖z‖=1 →
      ¬nearRational X H (A+7) (A+8) z →
        ‖twistedError X x t z - bareBilinear U x t z‖ ≤ H/(Real.log X)^A := by
  let K := A+1
  let B := A+7
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hscale := (isLittleO_log_rpow_rpow_atTop (B:ℝ) (by norm_num : (0:ℝ)<1/6)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [hn.eventually hscale,reduced_approximant B,cramer_deep_minor K,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 360,Filter.eventually_ge_atTop (4:ℕ)]
    with X hsmall hrat hcr hl hX
  intro H hlo hHX U hU x hx t ht z hz hoff
  let l := Real.log (X:ℝ)
  change 360≤l at hl
  have hlp : 0<l := by linarith
  have hl1 : 1≤l := by linarith
  have hXp : 0<(X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have hu : (U:ℝ)≤(X:ℝ)^(1/12:ℝ) :=
    (Nat.cast_le.mpr hU).trans (Nat.floor_le (Real.rpow_nonneg hXp.le _))
  have hu2 : ((U^2:ℕ):ℝ) ≤ (X:ℝ)^(1/6:ℝ) := by
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg U) hu 2).trans_eq
    rw [←Real.rpow_two,←Real.rpow_mul hXp.le]; norm_num
  have hB : l^B ≤ (X:ℝ)^(1/6:ℝ) := by
    simpa only [l,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _),one_mul] using hsmall
  have huR : ((U^2:ℕ):ℝ) ≤ H/l^B := by
    apply (le_div_iff₀ (pow_pos hlp _)).mpr
    calc
      _ ≤ (X:ℝ)^(1/6:ℝ)*(X:ℝ)^(1/6:ℝ) :=
        mul_le_mul hu2 hB (pow_nonneg hlp.le _) (Real.rpow_nonneg hXp.le _)
      _ = (X:ℝ)^(1/3:ℝ) := by rw [←Real.rpow_add hXp]; norm_num
      _ ≤ _ := hlo
  have huH : U^2≤H := by exact_mod_cast huR.trans (div_le_self (Nat.cast_nonneg H) (one_le_pow₀ hl1))
  obtain ⟨hxl,hxu⟩ := mem_Ico.mp hx
  have hUx : U≤x := (show U≤U^2 by simpa [sq] using Nat.le_mul_self U).trans (huH.trans (hHX.trans hxl))
  let θ := z.arg/(2*Real.pi)
  have hzθ : phase θ=z := phase_from_arg z hz
  obtain ⟨a,q,hq,hcop,hacc,hden,hsize⟩ := hrat H hlo θ (by rw [hzθ]; exact hoff)
  have hcost := hyperbolic_short_bound (X:=X) (by change 2≤l; linarith) hHX hq huR hden.le hsize
  have hmain := translated_typeI_cost hX (by omega : x+1+t≤4*X) huH hHX ht θ a q hq hcop hacc
  rw [hzθ] at hmain
  have hI : ‖intervalSum (firstTerm U) x t z - intervalSum (secondTerm U) x t z‖ ≤ H/l^K := by
    apply hmain.trans
    calc
      _ ≤ 5*l*(72*((H:ℝ)/l^B)*l) := mul_le_mul_of_nonneg_left hcost (by positivity)
      _ = ((H:ℝ)/l^K)*(360/l^4) := by
        change 5*l*(72*((H:ℝ)/l^(K+6))*l) = _
        rw [pow_add]; field_simp [hlp.ne']; ring
      _ ≤ _ := by
        apply mul_le_of_le_one_right (by positivity)
        apply (div_le_one (pow_pos hlp _)).mpr
        exact hl.trans (by simpa only [pow_one] using pow_le_pow_right₀ hl1 (by norm_num : 1≤4))
  rw [bare_window hUx]
  calc
    _ ≤ _ := norm_sub_le ..
    _ ≤ (H:ℝ)/l^K+H/l^K := add_le_add hI (hcr H hlo hHX x t ht z hz hoff)
    _ = ((H:ℝ)/l^A)*(2/l) := by dsimp only [K]; rw [pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hlp).mpr (by linarith))

private noncomputable def divisorSide (U : ℕ) : ArithmeticFunction ℝ :=
  high U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

noncomputable def clipCoefficient (f : ArithmeticFunction ℝ) (T : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => if |f d| ≤ T then f d else 0, by split <;> simp⟩

private theorem clip_tail (f : ArithmeticFunction ℝ) (T : ℝ) (d : ℕ) (hT : 0<T) :
    |f d-clipCoefficient f T d| ≤ |f d|^2/T := by
  apply (le_div_iff₀ hT).mpr
  change |f d-(if |f d| ≤ T then f d else 0)| * T ≤ _
  split
  · simpa only [sub_self,abs_zero,zero_mul,sq_abs] using sq_nonneg (f d)
  · rename_i hlarge
    rw [sub_zero,sq]; exact mul_le_mul_of_nonneg_left (le_of_not_ge hlarge) (abs_nonneg _)

noncomputable def boundedDivisorSide (U : ℕ) (T : ℝ) : ArithmeticFunction ℝ := clipCoefficient (divisorSide U) T

noncomputable def boundedBilinear (U : ℕ) (T : ℝ) (x t : ℕ) (z : ℂ) : ℂ :=
  intervalSum (boundedDivisorSide U T * high U ArithmeticFunction.vonMangoldt) x t z

theorem boundedDivisorSide_bound (U d : ℕ) {T : ℝ} (hT : 0≤T) : |boundedDivisorSide U T d| ≤ T := by
  change |if |divisorSide U d|≤T then _ else 0| ≤ _
  split <;> simp_all

private theorem divisorSide_bound (U d : ℕ) : |divisorSide U d| ≤ (d.divisors.card:ℝ) := by
  rw [divisorSide,ArithmeticFunction.coe_mul_zeta_apply]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j ∈ d.divisors,(1:ℝ) := by
      apply sum_le_sum
      intro j _
      change |if U<j then ((ArithmeticFunction.moebius j:ℤ):ℝ) else 0| ≤ 1
      split
      · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=j)
      · norm_num
    _ = _ := by simp

private theorem divisor_tail_bound (U d : ℕ) {T : ℝ} (hT : 0<T) :
    |divisorSide U d-boundedDivisorSide U T d| ≤ (((ArithmeticFunction.zeta^4) d:ℕ):ℝ)/T := by
  apply (clip_tail (divisorSide U) T d hT).trans
  apply div_le_div_of_nonneg_right _ hT.le
  calc _ ≤ (d.divisors.card:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) (divisorSide_bound ..) 2
       _ ≤ _ := by exact_mod_cast DivisorSquareMean.card_divisors_sq_le_zeta_four d

private theorem log_three_mul {X : ℕ} (hX : 3≤X) :
    Real.log ((3*X:ℕ):ℝ) ≤ 2*Real.log X := by
  have hx : 0<(X:ℝ) := by exact_mod_cast (by omega : 0<X)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hx.ne']
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hX : (3:ℝ)≤X)]

private theorem bilinear_tail_point {X n : ℕ} (hX : 3≤X) (hn : n≤3*X) (U : ℕ)
    {T : ℝ} (hT : 0<T) :
    |bilinearTerm U n - (boundedDivisorSide U T * high U ArithmeticFunction.vonMangoldt) n| ≤
      (2*Real.log X/T)*(((ArithmeticFunction.zeta^5) n:ℕ):ℝ) := by
  let α := divisorSide U - boundedDivisorSide U T
  let β := high U ArithmeticFunction.vonMangoldt
  have hid : bilinearTerm U n - (boundedDivisorSide U T * β) n = (α*β) n := by
    dsimp only [α]
    rw [sub_mul]
    rfl
  have hb (d : ℕ) : |β (n/d)| ≤ 2*Real.log X := by
    change |if U < n/d then ArithmeticFunction.vonMangoldt (n/d) else 0| ≤ _
    split
    · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        ((log_mono_nat ((Nat.div_le_self n d).trans hn)).trans (log_three_mul hX))
    · rw [abs_zero]; positivity
  rw [hid,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun d j => α d*β j)]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ d ∈ n.divisors, (2*Real.log X/T)*(((ArithmeticFunction.zeta^4) d:ℕ):ℝ) := by
      apply sum_le_sum
      intro d _
      rw [abs_mul]
      exact (mul_le_mul (divisor_tail_bound U d hT) (hb d) (abs_nonneg _)
        (div_nonneg (Nat.cast_nonneg _) hT.le)).trans_eq (by ring)
    _ = _ := by rw [←mul_sum,show ArithmeticFunction.zeta^5 = ArithmeticFunction.zeta^4 * ArithmeticFunction.zeta
      from pow_succ _ 4,ArithmeticFunction.mul_zeta_apply,Nat.cast_sum]

private noncomputable def tailMajorant (X B n : ℕ) : ℝ :=
  (2*Real.log X/(Real.log X)^B)*(((ArithmeticFunction.zeta^5) n:ℕ):ℝ)

private theorem tailMajorant_nonneg (X B n : ℕ) : 0 ≤ tailMajorant X B n :=
  mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
    (pow_nonneg (Real.log_natCast_nonneg _) _)) (Nat.cast_nonneg _)

private theorem tailMajorant_mass (A : ℕ) {X : ℕ} (hX : 3≤X) (hl : 486≤Real.log X) :
    (∑ n ∈ Ioc 0 (3*X), tailMajorant X (2*A+6) n) ≤ X/(Real.log X)^(2*A) := by
  let l := Real.log (X:ℝ)
  change 486≤l at hl
  have hlp : 0<l := by linarith
  have hs := DivisorSquareMean.sum_zeta_pow_le_harmonic 4 (3*X)
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] at hs
  have hh : (harmonic (3*X):ℝ)≤3*l :=
    (harmonic_le_one_add_log _).trans (by linarith only [log_three_mul hX,hl])
  have hh0 := DivisorSquareMean.real_harmonic_nonneg (3*X)
  simp only [tailMajorant,←mul_sum]
  calc
    _ ≤ (2*l/l^(2*A+6))*(3*(X:ℝ)*(3*l)^4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh0 hh 4) (by positivity))
    _ = ((X:ℝ)/l^(2*A))*(486/l) := by rw [pow_add]; field_simp [hlp.ne']; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hlp).mpr hl)

/-- One exceptional set controls all cutoffs, subintervals and phases in the removal of large coefficients. -/
theorem bilinear_truncation (A : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ, 0 < H → H≤X →
      ∃ B : Finset ℕ, (B.card:ℝ) ≤ X/(Real.log X)^A ∧ ∀ x ∈ Ico X (2*X), x ∉ B →
        ∀ t ≤ H, ∀ U : ℕ, ∀ z : ℂ, ‖z‖=1 →
          ‖bareBilinear U x t z - boundedBilinear U ((Real.log X)^(2*A+6)) x t z‖ ≤ H/(Real.log X)^A := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 486,Filter.eventually_ge_atTop (3:ℕ)] with X hl hX
  intro H hH hHX
  let V := (Real.log X)^(2*A+6)
  let G := tailMajorant X (2*A+6)
  have hV : 0<V := pow_pos (by change 486 ≤ Real.log (X:ℝ) at hl; linarith) _
  obtain ⟨B,hB,hgood⟩ := RationalArcs.start_budget_of_mass G (tailMajorant_nonneg X (2*A+6)) (by omega : 2≤X)
    hH hHX (tailMajorant_mass A hX hl)
  refine ⟨B,hB,?_⟩
  intro x hx hnot t ht U z hz
  unfold bareBilinear boundedBilinear intervalSum
  rw [←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ n ∈ Ioc x (x+t), G n := by
      apply sum_le_sum
      intro n hn
      rw [←sub_mul,←Complex.ofReal_sub,norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
      have hn3 : n≤3*X := by have := (mem_Ioc.mp hn).2; have := (mem_Ico.mp hx).2; omega
      exact bilinear_tail_point hX hn3 U hV
    _ ≤ ∑ n ∈ Ioc x (x+H), G n := sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc le_rfl (by omega)) (fun n _ _ => tailMajorant_nonneg ..)
    _ ≤ _ := hgood x hx hnot

/-- On the deeper arcs the Mangoldt error is approximated by a bilinear sum with bounded coefficients. -/
theorem bounded_deep_reduction (A : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ, (X:ℝ)^(1/3:ℝ) ≤ H → H≤X →
      ∃ B : Finset ℕ, (B.card:ℝ) ≤ X/(Real.log X)^A ∧ ∀ x ∈ Ico X (2*X), x ∉ B →
      ∀ U ≤ ⌊(X:ℝ)^(1/12:ℝ)⌋₊, ∀ t ≤ H, ∀ z : ℂ, ‖z‖=1 → ¬nearRational X H (A+8) (A+9) z →
        ‖twistedError X x t z - boundedBilinear U ((Real.log X)^(2*(A+1)+6)) x t z‖ ≤ H/(Real.log X)^A := by
  let K := A+1
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [bilinear_truncation K,deep_vaughan_reduction K,hlog.eventually_ge_atTop 2,
    Filter.eventually_ge_atTop (1:ℕ)] with X htrim hraw hl hX
  intro H hlo hHX
  let l := Real.log (X:ℝ)
  change 2≤l at hl
  have hlp : 0<l := by linarith
  have hxp : 0<(X:ℝ) := by exact_mod_cast hX
  have hH : 0<H := by exact_mod_cast (Real.rpow_pos_of_pos hxp (1/3:ℝ)).trans_le hlo
  obtain ⟨B,hB,hgood⟩ := htrim H hH hHX
  have hmono : l^A ≤ l^K := pow_le_pow_right₀ (by linarith) (Nat.le_succ A)
  refine ⟨B,hB.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hlp _) hmono),?_⟩
  intro x hx hb U hU t ht z hz hoff
  have hf := hraw H hlo hHX U hU x hx t ht z hz hoff
  have hg := hgood x hx hb t ht U z hz
  calc
    _ ≤ ‖twistedError X x t z-bareBilinear U x t z‖ +
        ‖bareBilinear U x t z-boundedBilinear U (l^(2*K+6)) x t z‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ (H:ℝ)/l^K+H/l^K := add_le_add hf hg
    _ = ((H:ℝ)/l^A)*(2/l) := by dsimp only [K]; rw [pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hlp).mpr hl)

namespace Spectrum

open Finset

private noncomputable def initial (f : ℕ → ℂ) (n : ℕ) (z : ℂ) := ∑ i ∈ range n, f i*z^i

private theorem unit_power {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1) (n : ℕ) :
    ‖z^n-w^n‖ ≤ (n:ℝ)*‖z-w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z^(n+1)-w^(n+1)=z^n*(z-w)+(z^n-w^n)*w by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_pow,hz,one_pow,one_mul,norm_mul,hw,mul_one,Nat.cast_succ]
    linarith

private theorem initial_phase {f : ℕ → ℂ} {L c : ℕ} (hc : c≤L) {W : ℝ} (hW : 0≤W)
    (hf : ∀ j<L, ‖f j‖≤W) {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1) :
    ‖initial f c z-initial f c w‖ ≤ W*(L:ℝ)^2*‖z-w‖ := by
  unfold initial
  rw [←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _j ∈ range c,W*((L:ℝ)*‖z-w‖) := by
      apply sum_le_sum
      intro j hj
      have hjL := (mem_range.mp hj).trans_le hc
      rw [←mul_sub,norm_mul]
      exact mul_le_mul (hf j hjL) ((unit_power hz hw j).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hjL.le) (norm_nonneg _))) (norm_nonneg _) hW
    _ = (c:ℝ)*(W*(L*‖z-w‖)) := by simp
    _ ≤ (L:ℝ)*(W*(L*‖z-w‖)) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
    _ = _ := by ring

private theorem initial_tail {f : ℕ → ℂ} {L c k : ℕ} (hc : c≤k) (hk : k≤L)
    {W : ℝ} (hf : ∀ j<L, ‖f j‖≤W) {z : ℂ} (hz : ‖z‖=1) :
    ‖initial f k z-initial f c z‖ ≤ ((k-c:ℕ):ℝ)*W := by
  have he := sum_range_add_sum_Ico (fun j => f j*z^j) hc
  change (∑ j ∈ range c,f j*z^j)+(∑ j ∈ Ico c k,f j*z^j)=∑ j ∈ range k,f j*z^j at he
  unfold initial
  rw [←he,add_sub_cancel_left]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _j ∈ Ico c k,W := sum_le_sum (fun j hj => by
      rw [norm_mul,norm_pow,hz,one_pow,mul_one]; exact hf j ((mem_Ico.mp hj).2.trans_le hk))
    _ = _ := by simp

private theorem grid_energy {Q L c : ℕ} [NeZero Q] (hc : c≤L) (f : ℕ→ℂ)
    {W : ℝ} (hf : ∀ j<L, ‖f j‖≤W) :
    (∑ r : ZMod Q, ‖initial f c (ZMod.stdAddChar r)‖^2) ≤ ((L:ℝ)+Q)*L*W^2 := by
  let g := fun n : ℕ => if n<c then f n else 0
  have hsum {E : Type} [AddCommMonoid E] (b : ℕ → E) :
      (∑ n ∈ range (L+1), if n<c then b n else 0)=∑ n ∈ range c,b n := by
    rw [←sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [mem_filter,mem_range]
    omega
  have hphase (r : ZMod Q) (n : ℕ) : ZMod.stdAddChar (r*(n:ZMod Q)) = (ZMod.stdAddChar r)^n := by
    rw [mul_comm,←nsmul_eq_mul,AddChar.map_nsmul_eq_pow]
  have heq (r : ZMod Q) : (∑ n ∈ range (L+1), g n*ZMod.stdAddChar (r*(n:ZMod Q)))=initial f c (ZMod.stdAddChar r) := by
    simp only [g,ite_mul,zero_mul,hphase,hsum,initial]
  have he := Conjectures.Goldbach.FiniteLargeSieve L Q g
  simp_rw [heq] at he
  have hnorm : (∑ n ∈ range (L+1), ‖g n‖^2)=∑ n ∈ range c, ‖f n‖^2 := by
    apply Eq.trans _ (hsum (fun n => ‖f n‖^2))
    apply sum_congr rfl
    intro j _
    by_cases hj : j<c <;> simp [g,hj]
  have hmass : (∑ n ∈ range c, ‖f n‖^2) ≤ (L:ℝ)*W^2 := calc
    _ ≤ ∑ _j ∈ range c,W^2 := sum_le_sum (fun j hj => pow_le_pow_left₀ (norm_nonneg _) (hf j ((mem_range.mp hj).trans_le hc)) 2)
    _ = (c:ℝ)*W^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg W)
  rw [hnorm] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq (by ring))

private theorem nearest_root {Q : ℕ} [NeZero Q] (z : ℂ) (hz : ‖z‖=1) :
    ∃ r : ZMod Q, ‖z-ZMod.stdAddChar r‖ ≤ Real.pi/Q := by
  let θ := z.arg/(2*Real.pi)
  let a := round ((Q:ℝ)*θ)
  let β := (a:ℝ)/Q
  have hq : 0<(Q:ℝ) := by exact_mod_cast NeZero.pos Q
  have hroot : ZMod.stdAddChar (a:ZMod Q)=phase β := by
    rw [ZMod.stdAddChar_coe]
    unfold phase β
    congr 1
    push_cast; ring
  have hdist : |θ-β| ≤ (1/2:ℝ)/Q := by
    have he : θ-β=((Q:ℝ)*θ-a)/Q := by dsimp [β]; field_simp
    rw [he,abs_div,abs_of_pos hq]
    exact div_le_div_of_nonneg_right (abs_sub_round _) hq.le
  refine ⟨(a:ZMod Q),?_⟩
  rw [hroot,←phase_from_arg z hz]
  calc
    _ ≤ 2*Real.pi*|θ-β| := phase_chord θ β
    _ ≤ 2*Real.pi*((1/2:ℝ)/Q) := mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = _ := by ring

/-- A single list of frequencies covers every large Fourier sum on subintervals of a given block. -/
theorem subinterval_frequency_cover {Q L d : ℕ} [NeZero Q] (hd : 0<d) (f : ℕ→ℂ)
    {W lam : ℝ} (hW : 0≤W) (hlam : 0<lam) (hf : ∀ j<L, ‖f j‖≤W)
    (hstep : ((d-1:ℕ):ℝ)*W ≤ lam/8) (hnet : W*(L:ℝ)^2*(Real.pi/Q) ≤ lam/8) :
    ∃ P : Finset (ZMod Q), (P.card:ℝ)*(lam/4)^2 ≤ ((L/d+1:ℕ):ℝ)*(((L:ℝ)+Q)*L*W^2) ∧
      ∀ s t : ℕ, s≤t → t≤L → ∀ z : ℂ, ‖z‖=1 → lam≤‖∑ j ∈ Ico s t,f j*z^j‖ →
        ∃ r ∈ P, ‖z-ZMod.stdAddChar r‖ ≤ Real.pi/Q := by
  let J := range (L/d+1)
  let large := fun i : ℕ => univ.filter (fun r : ZMod Q => lam/4 ≤ ‖initial f (i*d) (ZMod.stdAddChar r)‖)
  let P := J.biUnion large
  have hcut (i : ℕ) (hi : i∈J) : i*d≤L :=
    (Nat.mul_le_mul_right d (show i≤L/d by have := mem_range.mp hi; omega)).trans (Nat.div_mul_le_self L d)
  have hcount (i : ℕ) (hi : i∈J) : ((large i).card:ℝ)*(lam/4)^2 ≤ ((L:ℝ)+Q)*L*W^2 := calc
    _ = ∑ _r ∈ large i,(lam/4)^2 := by simp
    _ ≤ ∑ r ∈ large i, ‖initial f (i*d) (ZMod.stdAddChar r)‖^2 :=
      sum_le_sum (fun r hr => pow_le_pow_left₀ (by positivity) (mem_filter.mp hr).2 2)
    _ ≤ ∑ r : ZMod Q, ‖initial f (i*d) (ZMod.stdAddChar r)‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := grid_energy (hcut i hi) f hf
  refine ⟨P,?_,?_⟩
  · have hcard : (P.card:ℝ) ≤ ∑ i ∈ J,((large i).card:ℝ) := by exact_mod_cast card_biUnion_le (s:=J) (t:=large)
    apply (mul_le_mul_of_nonneg_right hcard (sq_nonneg (lam/4))).trans
    rw [sum_mul]
    exact (sum_le_sum hcount).trans_eq (by simp [J])
  · intro s t hst ht z hz hlarge
    have hid : (∑ j ∈ Ico s t,f j*z^j) = initial f t z-initial f s z := by
      have h := sum_range_add_sum_Ico (fun j => f j*z^j) hst
      unfold initial
      rw [eq_sub_iff_add_eq,add_comm]
      exact h
    rw [hid] at hlarge
    have hsplit := hlarge.trans (norm_sub_le ..)
    obtain ⟨k,hk,hhigh⟩ : ∃ k≤L, lam/2≤‖initial f k z‖ := by
      by_cases h : lam/2≤‖initial f t z‖
      · exact ⟨t,ht,h⟩
      · exact ⟨s,hst.trans ht,by linarith⟩
    let i := k/d
    let c := i*d
    have hck : c≤k := Nat.div_mul_le_self k d
    have hcL := hck.trans hk
    have hi : i∈J := mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hk))
    have hrem : k-c≤d-1 := by
      have hm := Nat.mod_add_div k d
      have hl := Nat.mod_lt k hd
      change k-(k/d)*d≤d-1
      rw [Nat.mul_comm (k/d) d]; omega
    obtain ⟨r,hr⟩ := nearest_root (Q:=Q) z hz
    let w := ZMod.stdAddChar r
    have hw : ‖w‖=1 := by simp [w,ZMod.stdAddChar_apply]
    have hphase := (initial_phase hcL hW hf hz hw).trans ((mul_le_mul_of_nonneg_left hr (by positivity)).trans hnet)
    have hend := (initial_tail hck hk hf hz).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrem) hW).trans hstep)
    have hh : lam/4≤‖initial f c w‖ := by
      have h₁ := norm_sub_norm_le (initial f k z) (initial f c z)
      have h₂ := norm_sub_norm_le (initial f c z) (initial f c w)
      linarith only [hhigh,hphase,hend,h₁,h₂]
    exact ⟨r,mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hh⟩⟩,hr⟩

/-- The number of centers depends on the coefficient bound and relative correlation, uniformly in block length. -/
theorem scaled_subinterval_spectrum {L : ℕ} (hL : 0 < L) (f : ℕ→ℂ) {W η : ℝ}
    (hη : 0<η) (hηW : η≤W) (hf : ∀ j<L, ‖f j‖≤W) :
    ∃ P : Finset ℂ, (P.card:ℝ) ≤ 4896*(W/η)^4 ∧ (∀ w ∈ P, ‖w‖=1) ∧
      ∀ s t : ℕ, s≤t → t≤L → ∀ z : ℂ, ‖z‖=1 → η*(L:ℝ) ≤ ‖∑ j ∈ Ico s t,f j*z^j‖ →
        ∃ w ∈ P, ‖z-w‖ ≤ η/(8*W*L) := by
  let R := W/η
  have hR1 : 1≤R := (one_le_div hη).mpr hηW
  have hR : 0<R := by linarith
  have hW : 0<W := hη.trans_le hηW
  have hL1 : 1≤(L:ℝ) := by exact_mod_cast hL
  have hLp : 0<(L:ℝ) := by exact_mod_cast hL
  have hRL : 1≤R*(L:ℝ) := one_le_mul_of_one_le_of_one_le hR1 hL1
  have hW' : W=R*η := (div_mul_cancel₀ W hη.ne').symm
  let d := ⌊(L:ℝ)/(8*R)⌋₊+1
  let Q := ⌈32*R*(L:ℝ)⌉₊
  have hd : 0 < d := Nat.zero_lt_succ _
  have hq : 0 < Q := Nat.ceil_pos.mpr (by positivity)
  let : NeZero Q := ⟨hq.ne'⟩
  have hqlo : 32*R*(L:ℝ)≤(Q:ℝ) := Nat.le_ceil _
  have hqhi : (Q:ℝ)≤33*R*(L:ℝ) := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0≤32*R*(L:ℝ))
    change (Q:ℝ)<_ at hh
    linarith only [hh,hRL]
  have hstep : ((d-1:ℕ):ℝ)*W ≤ η*(L:ℝ)/8 := calc
    _ ≤ ((L:ℝ)/(8*R))*W := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hW.le
    _ = _ := by rw [hW']; field_simp
  have hclose : Real.pi/Q ≤ 1/(8*R*(L:ℝ)) := calc
    _ ≤ 4/(32*R*(L:ℝ)) := div_le_div₀ (by positivity) Real.pi_le_four (by positivity) hqlo
    _ = _ := by ring
  have hnet : W*(L:ℝ)^2*(Real.pi/Q) ≤ η*(L:ℝ)/8 :=
    (mul_le_mul_of_nonneg_left hclose (by positivity)).trans_eq (by rw [hW']; field_simp)
  obtain ⟨S,hcard,hgood⟩ := subinterval_frequency_cover (Q:=Q) hd f hW.le (mul_pos hη hLp) hf hstep hnet
  have hcount : ((L/d+1:ℕ):ℝ) ≤ 9*R := by
    have hfloor := Nat.lt_floor_add_one ((L:ℝ)/(8*R))
    have hlt : (L:ℝ)/(8*R)<(d:ℝ) := by simpa only [d,Nat.cast_add,Nat.cast_one] using hfloor
    have hmul := (div_lt_iff₀ (by positivity : 0<8*R)).mp hlt
    have hp : (L:ℝ)/(d:ℝ) ≤ 8*R := (div_le_iff₀ (by exact_mod_cast hd)).mpr (by linarith only [hmul])
    have hh := (Nat.cast_div_le (α:=ℝ) (m:=L) (n:=d)).trans hp
    push_cast; linarith only [hh,hR1]
  have hsize : (L:ℝ)+Q ≤ 34*R*(L:ℝ) := by
    have he := le_mul_of_one_le_left hLp.le hR1
    linarith
  let P := S.image (fun r : ZMod Q => ZMod.stdAddChar r)
  have hset : (P.card:ℝ) ≤ S.card := by exact_mod_cast card_image_le
  refine ⟨P,hset.trans ?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos (by positivity : 0<η*(L:ℝ)/4))
    calc _ ≤ _ := hcard
         _ ≤ (9*R)*((34*R*(L:ℝ))*L*W^2) := by gcongr
         _ = (4896*R^4)*(η*(L:ℝ)/4)^2 := by rw [hW']; ring
  · intro w hw
    obtain ⟨r,_,rfl⟩ := mem_image.mp hw
    simp [ZMod.stdAddChar_apply]
  · intro s t hs ht z hz hlarge
    obtain ⟨r,hr,hnear⟩ := hgood s t hs ht z hz hlarge
    exact ⟨ZMod.stdAddChar r,mem_image_of_mem _ hr,hnear.trans (hclose.trans_eq (by rw [hW']; field_simp))⟩

/-- A factor in the bounded Vaughan sum sees a Mangoldt sum in a divided interval. -/
noncomputable def cofactorSum (U x t a : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Ioc (max U (x/a)) ((x+t)/a), (ArithmeticFunction.vonMangoldt n:ℂ)*(z^a)^n

private theorem shifted_Ico {y s t : ℕ} (hys : y ≤ s) (f : ℕ→ℂ) (w : ℂ) :
    (∑ n ∈ Ico s t, f n*w^n) = w^y*(∑ j ∈ Ico (s-y) (t-y), f (y+j)*w^j) := by
  rw [sum_Ico_eq_sum_range,sum_Ico_eq_sum_range,show (t-y)-(s-y)=t-s by omega,mul_sum]
  apply sum_congr rfl
  intro j _
  have he : y+(s-y+j)=s+j := by omega
  rw [he, mul_left_comm,←pow_add,he]

noncomputable def dividedSum (β : ℕ→ℂ) (U x t a : ℕ) (z : ℂ) : ℂ :=
  ∑ n∈Ioc (max U (x/a)) ((x+t)/a), β n*(z^a)^n

/-- A common spectrum controls every divided subinterval for the same bounded coefficient. -/
theorem divided_interval_cover {y L : ℕ} (hL : 0 < L) (β : ℕ→ℂ) {W η : ℝ}
    (hη : 0 < η) (hηW : η ≤ W) (hweight : ∀ j < 2*L, ‖β (y+j)‖ ≤ W) :
    ∃ P : Finset ℂ, (P.card:ℝ) ≤ 4896*(W/η)^4 ∧ (∀ w∈P, ‖w‖=1) ∧
      ∀ x t a U : ℕ, 0 < a → y ≤ x/a → x/a < y+L → t ≤ a*L → ∀ z : ℂ, ‖z‖=1 →
      η*((2*L:ℕ):ℝ) ≤ ‖dividedSum β U x t a z‖ → ∃ w∈P, ‖z^a-w‖ ≤ η/(8*W*(2*L:ℕ)) := by
  let f := fun j : ℕ => β (y+j)
  have hf (j : ℕ) (hj : j < 2*L) : ‖f j‖ ≤ W := hweight j hj
  obtain ⟨P,hP,hunit,hcover⟩ := scaled_subinterval_spectrum (by omega : 0 < 2*L) f hη hηW hf
  refine ⟨P,hP,hunit,?_⟩
  intro x t a U ha hlow hhigh ht z hz hcor
  let s := max U (x/a)+1
  let e := (x+t)/a+1
  have hinterval : Ioc (max U (x/a)) ((x+t)/a)=Ico s e := by ext n; simp only [mem_Ioc,mem_Ico,s,e]; omega
  have hy : y ≤ s := by dsimp only [s]; omega
  have heL : e-y ≤ 2*L := by
    have hdiv := Nat.div_le_div_right (Nat.add_le_add_left ht x) (c:=a)
    rw [Nat.add_mul_div_left _ _ ha] at hdiv
    dsimp only [e]; omega
  have hw : ‖z^a‖=1 := by rw [norm_pow,hz,one_pow]
  have hn : ‖dividedSum β U x t a z‖ = ‖∑ j ∈ Ico (s-y) (e-y), f j*(z^a)^j‖ := by
    unfold dividedSum
    rw [hinterval,shifted_Ico hy β (z^a),norm_mul,norm_pow,hw,one_pow,one_mul]
  rw [hn] at hcor
  have hse : s-y≤e-y := by
    by_contra! h
    rw [Ico_eq_empty_of_le h.le,sum_empty,norm_zero] at hcor
    have := mul_pos hη (by exact_mod_cast (by omega : 0<2*L) : (0:ℝ)<(2*L:ℕ))
    linarith
  exact hcover _ _ hse heL _ hw hcor

/-- A common list works for all divided intervals based in the same block and every Vaughan cutoff. -/
theorem cofactor_frequency_cover {y L : ℕ} (hL : 0 < L) {W η : ℝ}
    (hη : 0<η) (hηW : η≤W) (hweight : Real.log (y+2*L:ℕ)≤W) :
    ∃ P : Finset ℂ, (P.card:ℝ) ≤ 4896*(W/η)^4 ∧ (∀ w ∈ P, ‖w‖=1) ∧
      ∀ (x t a U : ℕ), 0 < a → y≤x/a → x/a<y+L → t≤a*L → ∀ z : ℂ, ‖z‖=1 →
      η*((2*L:ℕ):ℝ) ≤ ‖cofactorSum U x t a z‖ → ∃ w∈P, ‖z^a-w‖ ≤ η/(8*W*(2*L:ℕ)) := by
  let f := fun j : ℕ => (ArithmeticFunction.vonMangoldt (y+j):ℂ)
  have hf (j : ℕ) (hj : j<2*L) : ‖f j‖≤W := by
    rw [show f j=(ArithmeticFunction.vonMangoldt (y+j):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log.trans ((log_mono_nat (by omega : y+j≤y+2*L)).trans hweight)
  exact divided_interval_cover hL (fun n => (ArithmeticFunction.vonMangoldt n:ℂ)) hη hηW hf

private theorem cofactor_reindex {a : ℕ} (ha : 0 < a) (U x t : ℕ) (z : ℂ) :
    (∑ n ∈ (Ioc x (x+t)).filter (fun m => a ∣ m),
      (high U ArithmeticFunction.vonMangoldt (n/a):ℂ)*z^n) = cofactorSum U x t a z := by
  let : NeZero a := ⟨ha.ne'⟩
  have hfilter : (Ioc x (x+t)).filter (fun m => a ∣ m) =
      (Ioc x (x+t)).filter (fun m : ℕ => (m:ZMod a)=0) :=
    filter_congr (fun m _ => (ZMod.natCast_eq_zero_iff m a).symm)
  have hdiv := Nat.div_le_div_right (Nat.le_add_right x t) (c:=a)
  have hset : Ico (RationalArcs.apStart a 0 x) (RationalArcs.apStart a 0 x+RationalArcs.apLength a 0 x t) =
      Ioc (x/a) ((x+t)/a) := by
    ext j
    simp only [RationalArcs.apStart,RationalArcs.apLength,Nat.sub_zero,mem_Ico,mem_Ioc]; omega
  have hclip : (Ioc (x/a) ((x+t)/a)).filter (fun j => U<j) = Ioc (max U (x/a)) ((x+t)/a) := by
    ext j
    simp only [mem_filter,mem_Ioc,max_lt_iff]; omega
  rw [hfilter,RationalArcs.progression_sum (0:ZMod a) (by simp),ZMod.val_zero,hset,cofactorSum,←hclip,sum_filter]
  apply sum_congr rfl
  intro j _
  rw [Nat.zero_add,Nat.mul_div_cancel_left _ ha,pow_mul]
  change ((if U<j then ArithmeticFunction.vonMangoldt j else 0:ℝ):ℂ)*(z^a)^j = _
  by_cases h : U<j <;> simp [h]

private theorem divisorSide_zero {U d : ℕ} (h : d≤U) : divisorSide U d=0 := by
  rw [divisorSide,ArithmeticFunction.coe_mul_zeta_apply]
  apply sum_eq_zero
  intro j hj
  change (if U<j then _ else 0) = 0
  exact ite_eq_right (not_lt.mpr ((Nat.divisor_le hj).trans h))

/-- The large-coefficient truncation preserves the lower cutoffs on both factors. -/
theorem cofactor_expansion (U x t : ℕ) (T : ℝ) (z : ℂ) :
    boundedBilinear U T x t z = ∑ a ∈ Ioc U ((x+t)/(U+1)), (boundedDivisorSide U T a:ℂ)*cofactorSum U x t a z := by
  let D := x+t
  let α := boundedDivisorSide U T
  let β := high U ArithmeticFunction.vonMangoldt
  have hlow : intervalSum (α*β) x t z = intervalSum (low D α*β) x t z := by
    unfold intervalSum
    apply sum_congr rfl
    intro n hn
    have hpos : 0<n := (Nat.zero_le x).trans_lt (mem_Ioc.mp hn).1
    have he : (α*β) n=(low D α*β) n := by
      rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
      apply sum_congr rfl
      intro p hp
      have hdvd : p.1 ∣ n := ⟨p.2,(Nat.mem_divisorsAntidiagonal.mp hp).1.symm⟩
      have hd := (Nat.le_of_dvd hpos hdvd).trans (mem_Ioc.mp hn).2
      change α p.1 * β p.2 = (if p.1≤D then α p.1 else 0)*β p.2
      rw [ite_eq_left hd]
    rw [he]
  change intervalSum (α*β) x t z = _
  rw [hlow,window_convolution _ _ D _ _ _ (fun d hd => by simp [low,not_le.mpr hd])]
  calc
    _ = ∑ a ∈ Ioc 0 D, (α a:ℂ)*cofactorSum U x t a z := by
      apply sum_congr rfl
      intro a ha
      obtain ⟨hp,hD⟩ := mem_Ioc.mp ha
      change ((if a≤D then α a else 0:ℝ):ℂ)*_ = _
      rw [ite_eq_left hD,←cofactor_reindex hp]
    _ = _ := by
      symm
      apply sum_subset (Ioc_subset_Ioc (Nat.zero_le U) (Nat.div_le_self D (U+1)))
      intro a ha hout
      obtain ⟨hap,_⟩ := mem_Ioc.mp ha
      by_cases hsmall : a≤U
      · have he := divisorSide_zero hsmall
        have hα : α a=0 := by change (if |divisorSide U a|≤T then divisorSide U a else 0)=0; rw [he]; split <;> rfl
        rw [hα,Complex.ofReal_zero,zero_mul]
      · have hlarge : D/(U+1)<a := lt_of_not_ge (fun h => hout (mem_Ioc.mpr ⟨lt_of_not_ge hsmall,h⟩))
        have hprod := (Nat.div_lt_iff_lt_mul (Nat.succ_pos U)).mp hlarge
        have hj : (x+t)/a < U+1 := (Nat.div_lt_iff_lt_mul hap).mpr (by simpa [D,Nat.mul_comm] using hprod)
        have hmax : (x+t)/a ≤ max U (x/a) := (Nat.le_of_lt_succ hj).trans (le_max_left ..)
        rw [cofactorSum,Ioc_eq_empty_of_le hmax,sum_empty,mul_zero]

/-- A large bilinear sum forces large total Mangoldt correlation on the divided intervals. -/
theorem divided_correlation_bound (U x t : ℕ) {T : ℝ} (hT : 0≤T) (z : ℂ) :
    ‖boundedBilinear U T x t z‖ ≤ T*(∑ a ∈ Ioc U ((x+t)/(U+1)), ‖cofactorSum U x t a z‖) := by
  rw [cofactor_expansion,mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro a _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (boundedDivisorSide_bound U a hT) (norm_nonneg _)

def divisorBlock (U x t j : ℕ) : Finset ℕ :=
  (Ioc U ((x+t)/(U+1))).filter (fun a => Nat.log 2 a=j)

private theorem divisorBlock_range {U x t j a : ℕ} (ha : a∈divisorBlock U x t j) :
    a∈Ico (2^j) (2^(j+1)) := by
  obtain ⟨hI,hj⟩ := mem_filter.mp ha
  have hp : 0 < a := (Nat.zero_le U).trans_lt (mem_Ioc.mp hI).1
  rw [←hj]
  exact mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hp.ne',Nat.lt_pow_succ_log_self (by norm_num) _⟩

/-- A dyadic factor range captures the average share of a large bounded Vaughan sum. -/
theorem dyadic_divided_bound (U x t : ℕ) {T : ℝ} (hT : 0≤T) (z : ℂ) :
    ∃ j ≤ Nat.log 2 (x+t), ‖boundedBilinear U T x t z‖ ≤
      T*(Nat.log 2 (x+t)+1:ℕ)*(∑ a ∈ divisorBlock U x t j, ‖cofactorSum U x t a z‖) := by
  let I := Ioc U ((x+t)/(U+1))
  let J := range (Nat.log 2 (x+t)+1)
  let f := fun a => ‖cofactorSum U x t a z‖
  let mass := fun j => ∑ a ∈ divisorBlock U x t j, f a
  have hmap (a : ℕ) (ha : a∈I) : Nat.log 2 a∈J := mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right ((mem_Ioc.mp ha).2.trans (Nat.div_le_self ..))))
  have hsplit : (∑ j ∈ J,mass j) = ∑ a ∈ I,f a := sum_fiberwise_of_maps_to hmap f
  obtain ⟨j,hj,hmax⟩ := J.exists_max_image mass ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hjle := Nat.le_of_lt_succ (mem_range.mp hj)
  change j≤Nat.log 2 (x+t) at hjle
  refine ⟨j,hjle,?_⟩
  apply (divided_correlation_bound U x t hT z).trans
  change T*(∑ a ∈ I, f a) ≤ _
  rw [←hsplit]
  have hb : (∑ j ∈ J,mass j) ≤ ∑ _i ∈ J,mass j := sum_le_sum hmax
  apply (mul_le_mul_of_nonneg_left hb hT).trans_eq
  simp only [J,sum_const,card_range,nsmul_eq_mul,mass,f]
  ring

private theorem cofactor_length_bound {a L x t U : ℕ} {W : ℝ} (ha : 0 < a) (ht : t≤a*L)
    (hW : Real.log (x+t:ℕ)≤W) {z : ℂ} (hz : ‖z‖=1) : ‖cofactorSum U x t a z‖ ≤ (L:ℝ)*W := by
  let I := Ioc (max U (x/a)) ((x+t)/a)
  have hdiv := Nat.div_le_div_right (Nat.add_le_add_left ht x) (c:=a)
  rw [Nat.add_mul_div_left _ _ ha] at hdiv
  have hc : I.card≤L := by dsimp only [I]; rw [Nat.card_Ioc]; omega
  unfold cofactorSum
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _j ∈ I,W := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul,norm_pow,norm_pow,hz,one_pow,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        ((log_mono_nat ((mem_Ioc.mp hj).2.trans (Nat.div_le_self ..))).trans hW)
    _ = (I.card:ℝ)*W := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) ((Real.log_natCast_nonneg _).trans hW)

/-- On scales below the window, a large dyadic contribution needs many correlating divisors. -/
theorem many_large_cofactors {U x t j L : ℕ} {z : ℂ} (hz : ‖z‖=1) (hL : 0 < L) (ht : t≤2^j*L)
    {W η : ℝ} (hW : Real.log (x+t:ℕ)≤W) (hη : 0≤η)
    (hlarge : 2*η*((2^j:ℕ):ℝ)*L ≤ ∑ a ∈ divisorBlock U x t j, ‖cofactorSum U x t a z‖) :
    ∃ S ⊆ divisorBlock U x t j, η*((2^j:ℕ):ℝ) ≤ (S.card:ℝ)*W ∧
      ∀ a ∈ S, η*(L:ℝ) ≤ ‖cofactorSum U x t a z‖ := by
  let I := divisorBlock U x t j
  let f := fun a => ‖cofactorSum U x t a z‖
  let S := I.filter (fun a => η*L≤f a)
  have hcount : I.card≤2^j := by
    have hc := card_le_card (show I ⊆ Ico (2^j) (2^(j+1)) from fun _ ha => divisorBlock_range ha)
    rw [Nat.card_Ico,pow_succ] at hc
    omega
  have hrow (a : ℕ) (ha : a∈I) : f a ≤ η*L + (if a∈S then (L:ℝ)*W else 0) := by
    by_cases h : a∈S
    · rw [ite_eq_left h]
      have hb := (mem_Ico.mp (divisorBlock_range ha)).1
      have hp : 0 < a := (pow_pos (by norm_num : 0<(2:ℕ)) j).trans_le hb
      have hf := cofactor_length_bound (U:=U) hp (ht.trans (Nat.mul_le_mul_right L hb)) hW hz
      change f a ≤ _ at hf
      linarith only [hf,mul_nonneg hη (Nat.cast_nonneg L)]
    · rw [ite_eq_right h,add_zero]
      exact (lt_of_not_ge (fun h' => h (mem_filter.mpr ⟨ha,h'⟩))).le
  have hsum : (∑ a ∈ I,f a) ≤ (I.card:ℝ)*(η*L)+(S.card:ℝ)*((L:ℝ)*W) := by
    apply (sum_le_sum hrow).trans_eq
    rw [sum_add_distrib,←sum_filter]
    have he : I.filter (fun a => a∈S)=S := by ext a; simp only [S,mem_filter]; tauto
    rw [he]; simp
  have hhc := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount : (I.card:ℝ) ≤ (2^j:ℕ))
    (mul_nonneg hη (Nat.cast_nonneg L))
  refine ⟨S,filter_subset ..,?_,fun a ha => (mem_filter.mp ha).2⟩
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hL : (0:ℝ)<L)
  change 2*η*((2^j:ℕ):ℝ)*L ≤ ∑ a ∈ I, f a at hlarge
  linarith only [hlarge,hsum,hhc]

private theorem shared_centers {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) (block : ι→κ) (P : κ→Finset ℂ) (good : ι→ℂ→Prop) {K : ℝ}
    (hcount : ∀ y∈I.image block, ((P y).card:ℝ) ≤ K)
    (hcover : ∀ i ∈ I, ∃ z ∈ P (block i), good i z) :
    ∃ v : κ→ℂ, (∀ y∈I.image block, v y∈P y) ∧
      (I.card:ℝ) ≤ K*((I.filter (fun i => good i (v (block i)))).card:ℝ) := by
  let Y := I.image block
  let G := fun y => I.filter (fun i => block i=y)
  let hit := fun y z => (G y).filter (fun i => good i z)
  have choose_one (y : κ) : ∃ w : ℂ, y∈Y → w∈P y ∧ ∀ z∈P y, (hit y z).card ≤ (hit y w).card := by
    by_cases hy : y∈Y
    · obtain ⟨i,hi,he⟩ := mem_image.mp hy
      obtain ⟨u,hu,_⟩ := hcover i hi
      rw [he] at hu
      obtain ⟨w,hw,hm⟩ := (P y).exists_max_image (fun z => (hit y z).card) ⟨u,hu⟩
      exact ⟨w,fun _ => ⟨hw,hm⟩⟩
    · exact ⟨1,fun h => (hy h).elim⟩
  choose v hv using choose_one
  let E := I.filter (fun i => good i (v (block i)))
  have heq (y : κ) : hit y (v y) = E.filter (fun i => block i=y) := by
    ext i
    by_cases he : block i=y <;> simp [hit,G,E,he]
  have hrow (y : κ) (hy : y∈Y) : ((G y).card:ℝ) ≤ K*((E.filter (fun i => block i=y)).card:ℝ) := by
    have hsub : G y ⊆ (P y).biUnion (hit y) := by
      intro i hi
      obtain ⟨hI,hg⟩ := mem_filter.mp hi
      obtain ⟨w,hw,hh⟩ := hcover i hI
      rw [hg] at hw
      exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨hi,hh⟩⟩
    have hraw : (G y).card ≤ (P y).card * (hit y (v y)).card := calc
      _ ≤ ∑ z ∈ P y, (hit y z).card := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _z ∈ P y, (hit y (v y)).card := sum_le_sum (hv y hy).2
      _ = _ := by simp
    rw [←heq]
    exact (Nat.cast_le.mpr hraw).trans ((by simp only [Nat.cast_mul] : (((P y).card*(hit y (v y)).card:ℕ):ℝ) =
      ((P y).card:ℝ)*((hit y (v y)).card:ℝ)).le.trans (mul_le_mul_of_nonneg_right (hcount y hy) (Nat.cast_nonneg _)))
  have hIn : I.card=∑ y ∈ Y,(G y).card := card_eq_sum_card_image block I
  have hE : E.card=∑ y ∈ Y,(E.filter (fun i => block i=y)).card :=
    card_eq_sum_card_fiberwise (fun i hi => mem_image_of_mem block (mem_filter.mp hi).1)
  refine ⟨v,fun y hy => (hv y hy).1,?_⟩
  change (I.card:ℝ) ≤ K*(E.card:ℝ)
  rw [hIn,hE,Nat.cast_sum,Nat.cast_sum,mul_sum]
  exact sum_le_sum hrow

/-- Many divided correlations across a family share one frequency per smaller grid block. -/
theorem cofactor_shared_centers {X H U j L : ℕ} (hL : 0 < L) (hLX : L≤X) (hHX : H≤X)
    (hscale : H≤2^j*L) (E : Finset ℕ) (hE : E ⊆ Ico X (2*X))
    (t : ℕ→ℕ) (z : ℕ→ℂ) {W η : ℝ} (hη : 0<η) (hηW : η≤W) (hW : Real.log (4*X:ℕ)≤W)
    (ht : ∀ x∈E, t x≤H) (hz : ∀ x∈E, ‖z x‖=1)
    (hlarge : ∀ x∈E, 2*η*((2^j:ℕ):ℝ)*L ≤ ∑ a ∈ divisorBlock U x (t x) j, ‖cofactorSum U x (t x) a (z x)‖) :
    ∃ v : ℕ→ℂ, ∃ S : Finset (Σ _x : ↥E, ℕ), η*((2^j:ℕ):ℝ)*E.card ≤
      (4896*(W/(η/2))^4)*W*S.card ∧ ∀ e∈S,
      let x : ℕ := e.1
      let a := e.2
      let y := ((x/a)/L)*L
      a∈divisorBlock U x (t x) j ∧ η*L≤‖cofactorSum U x (t x) a (z x)‖ ∧
        ‖v y‖=1 ∧ ‖(z x)^a-v y‖ ≤ η/(32*W*L) := by
  have hWp := hη.trans_le hηW
  have select_rows (x : ↥E) := many_large_cofactors (hz x x.property) hL ((ht x x.property).trans hscale)
    ((log_mono_nat (show x.val+t x≤4*X by have := (mem_Ico.mp (hE x.property)).2; have := ht x x.property; omega)).trans hW)
    hη.le (hlarge x x.property)
  choose A hsub hsize hstrong using select_rows
  let I := E.attach.sigma A
  let y := fun e : (Σ _x : ↥E,ℕ) => ((e.1.val/e.2)/L)*L
  let K := 4896*(W/(η/2))^4
  let r := (η/2)/(8*W*((2*L:ℕ):ℝ))
  let rel := fun (e : Σ _x : ↥E,ℕ) (w : ℂ) => ‖(z e.1)^e.2-w‖≤r
  have hsource : η*((2^j:ℕ):ℝ)*E.card ≤ (I.card:ℝ)*W := by
    have hs := sum_le_sum (s:=E.attach) (fun x _ => hsize x)
    rw [sum_const,card_attach,nsmul_eq_mul,←sum_mul] at hs
    rw [show I.card=∑ x∈E.attach,(A x).card from Finset.card_sigma ..,Nat.cast_sum]
    linarith only [hs]
  have hbucket (e : Σ _x : ↥E,ℕ) : y e ≤ e.1.val/e.2 ∧ e.1.val/e.2 < y e+L := by
    refine ⟨Nat.div_mul_le_self _ _,?_⟩
    have hmod := Nat.mod_add_div (e.1.val/e.2) L
    have hlt := Nat.mod_lt (e.1.val/e.2) hL
    dsimp only [y]; rw [Nat.mul_comm _ L]; omega
  have hwhere (e : Σ _x : ↥E,ℕ) : y e ≤ 2*X :=
    (hbucket e).1.trans ((Nat.div_le_self ..).trans (mem_Ico.mp (hE e.1.property)).2.le)
  have family (b : ℕ) (hb : b≤2*X) := cofactor_frequency_cover (y:=b) hL (by linarith : 0<η/2)
    (by linarith : η/2≤W) ((log_mono_nat (by omega : b+2*L≤4*X)).trans hW)
  let P := fun b : ℕ => if hb : b≤2*X then (family b hb).choose else ∅
  have hcount (b : ℕ) (hb : b∈I.image y) : ((P b).card:ℝ) ≤ K := by
    obtain ⟨e,_,rfl⟩ := mem_image.mp hb
    simpa only [P,dite_eq_left (hwhere e)] using (family (y e) (hwhere e)).choose_spec.1
  have hcover (e : Σ _x : ↥E,ℕ) (he : e∈I) : ∃ w∈P (y e), rel e w := by
    have hA := (mem_sigma.mp he).2
    have hB := hsub e.1 hA
    have haM := (mem_Ico.mp (divisorBlock_range hB)).1
    have ha : 0 < e.2 := (pow_pos (by norm_num : 0<(2:ℕ)) j).trans_le haM
    obtain ⟨_,hc⟩ := (family (y e) (hwhere e)).choose_spec.2
    have hh := hc e.1 (t e.1) e.2 U ha (hbucket e).1 (hbucket e).2
      ((ht e.1 e.1.property).trans (hscale.trans (Nat.mul_le_mul_right L haM))) (z e.1) (hz e.1 e.1.property)
    have hs := hstrong e.1 e.2 hA
    have hcor : η/2*((2*L:ℕ):ℝ)≤‖cofactorSum U e.1 (t e.1) e.2 (z e.1)‖ := by push_cast; linarith only [hs]
    simpa only [P,dite_eq_left (hwhere e),rel,r] using hh hcor
  obtain ⟨v,hv,hn⟩ := shared_centers I y P rel hcount hcover
  let S := I.filter (fun e => rel e (v (y e)))
  refine ⟨v,S,hsource.trans ((mul_le_mul_of_nonneg_right hn hWp.le).trans_eq (by change (K*(S.card:ℝ))*W=K*W*S.card; ring)),?_⟩
  intro e he
  obtain ⟨hi,hnear⟩ := mem_filter.mp he
  have hA := (mem_sigma.mp hi).2
  have hroot := hv (y e) (mem_image_of_mem y hi)
  simp only [P,dite_eq_left (hwhere e)] at hroot
  refine ⟨hsub e.1 hA,hstrong e.1 e.2 hA,(family (y e) (hwhere e)).choose_spec.2.1 _ hroot,?_⟩
  exact hnear.trans_eq (by dsimp only [r]; push_cast; ring)

private theorem half_card_le_norm {s : Finset ℕ} {v : ℕ→ℂ} (h : ∀ i∈s, ‖v i-1‖≤1/2) :
    (s.card:ℝ)/2 ≤ ‖∑ i ∈ s,v i‖ := by
  have herr : ‖(∑ i∈s,v i)-(s.card:ℂ)‖ ≤ (s.card:ℝ)/2 := by
    rw [show (s.card:ℂ)=∑ _i∈s,(1:ℂ) by simp,←sum_sub_distrib]
    exact (norm_sum_le ..).trans ((sum_le_sum h).trans_eq (by simp; ring))
  have hh := norm_sub_norm_le (s.card:ℂ) (∑ i∈s,v i)
  rw [Complex.norm_natCast,norm_sub_rev] at hh
  linarith

/-- Frequent close returns of a rotation give a small denominator at the finer inverse-length scale. -/
theorem rotation_recurrence {P L m : ℕ} (hP : 0 < P) (hL : 0 < L) (S : Finset ℕ) (hS : S ⊆ Ico P L)
    {δ ε : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) (hdense : δ*(L:ℝ) ≤ S.card)
    (hm : 4896*(1/(δ/2))^4 < (m:ℝ)) (hsmall : (m:ℝ)*ε≤1/2) {w : ℂ} (hw : ‖w‖=1)
    (hreturn : ∀ n∈S, ‖w^n-1‖≤ε) :
    ∃ q : ℕ, 0<q ∧ q < m ∧ ‖w^q-1‖≤2*(q:ℝ)*ε/P := by
  let f := fun j : ℕ => if j∈S then (1:ℂ) else 0
  have hf (j : ℕ) (_ : j<L) : ‖f j‖≤1 := by by_cases hj : j∈S <;> simp [f,hj]
  obtain ⟨C,hcard,_,hcover⟩ := scaled_subinterval_spectrum hL f (by linarith : 0<δ/2) (by linarith : δ/2≤1) hf
  have hrepr (j : ℕ) : (∑ n ∈ Ico 0 L,f n*(w^j)^n) = ∑ n ∈ S,(w^j)^n := by
    have he : (Ico 0 L).filter (fun n => n∈S)=S := by
      ext n
      simp only [mem_filter,and_iff_right_iff_imp]
      exact fun hn => mem_Ico.mpr ⟨Nat.zero_le n,(mem_Ico.mp (hS hn)).2⟩
    rw [←he,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hn : n∈S <;> simp [f,hn]
  have pick (j : ℕ) (hj : j∈range m) : ∃ u∈C, ‖w^j-u‖ ≤ (δ/2)/(8*1*L) := by
    have hnear (n : ℕ) (hn : n∈S) : ‖(w^j)^n-1‖≤1/2 := by
      have he := unit_power (by rw [norm_pow,hw,one_pow] : ‖w^n‖=1) (norm_one (α:=ℂ)) j
      rw [one_pow,←pow_mul,Nat.mul_comm n j,pow_mul] at he
      exact he.trans ((mul_le_mul (Nat.cast_le.mpr (mem_range.mp hj).le) (hreturn n hn)
        (norm_nonneg _) (Nat.cast_nonneg _)).trans hsmall)
    have hh := half_card_le_norm hnear
    apply hcover 0 L (Nat.zero_le _) le_rfl (w^j) (by rw [norm_pow,hw,one_pow])
    rw [hrepr]
    linarith
  let v := fun j : ℕ => if hj : j∈range m then (pick j hj).choose else 1
  have hv (j : ℕ) (hj : j∈range m) : v j∈C ∧ ‖w^j-v j‖≤(δ/2)/(8*1*L) := by
    simpa only [v,dite_eq_left hj] using (pick j hj).choose_spec
  have hcardm : C.card < (range m).card := by rw [card_range]; exact_mod_cast hcard.trans_lt hm
  obtain ⟨i,hi,j,hj,hij,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcardm (fun k hk => (hv k hk).1)
  have hLp : 0<(L:ℝ) := by exact_mod_cast hL
  have hpick : ‖w^i-w^j‖ ≤ δ/(8*L) := calc
    _ ≤ ‖w^i-v i‖+‖v i-w^j‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ (δ/2)/(8*1*L)+(δ/2)/(8*1*L) := add_le_add (hv i hi).2 (by rw [he,norm_sub_rev]; exact (hv j hj).2)
    _ = _ := by ring
  have reduce {i j : ℕ} (hij : i<j) (hj : j∈range m) (hd : ‖w^j-w^i‖≤δ/(8*L)) :
      ∃ q : ℕ, 0<q ∧ q < m ∧ ‖w^q-1‖≤δ/(8*L) := by
    have heq : w^j-w^i=w^i*(w^(j-i)-1) := by rw [mul_sub,mul_one,←pow_add,show i+(j-i)=j by omega]
    rw [heq,norm_mul,norm_pow,hw,one_pow,one_mul] at hd
    exact ⟨j-i,by omega,(Nat.sub_le _ _).trans_lt (mem_range.mp hj),hd⟩
  obtain ⟨q,hq,hqm,hrough⟩ : ∃ q : ℕ, 0<q ∧ q < m ∧ ‖w^q-1‖≤δ/(8*L) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact reduce h hj (by rwa [norm_sub_rev])
    · exact reduce h hi hpick
  have hpos : 0<S.card := by exact_mod_cast (mul_pos hδ hLp).trans_le hdense
  obtain ⟨n,hn⟩ := card_pos.mp hpos
  obtain ⟨hPn,hnL⟩ := mem_Ico.mp (hS hn)
  have hqnorm : ‖w^q‖=1 := by rw [norm_pow,hw,one_pow]
  have hshort : (L:ℝ)*‖w^q-1‖ ≤ 1/2 := calc
    _ ≤ (L:ℝ)*(δ/(8*L)) := mul_le_mul_of_nonneg_left hrough hLp.le
    _ = δ/8 := by field_simp
    _ ≤ _ := by linarith
  have hgeo : (n:ℝ)/2 ≤ ‖∑ k ∈ range n,(w^q)^k‖ := by
    apply le_trans _ (half_card_le_norm (s:=range n) (v:=fun k => (w^q)^k) ?_)
    · simp
    intro k hk
    have he := unit_power hqnorm (norm_one (α:=ℂ)) k
    rw [one_pow] at he
    have hkL := (mem_range.mp hk).trans_le hnL.le
    exact he.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkL.le) (norm_nonneg _)).trans hshort)
  have hsharp : ‖(w^q)^n-1‖ ≤ (q:ℝ)*ε := by
    have he := unit_power (by rw [norm_pow,hw,one_pow] : ‖w^n‖=1) (norm_one (α:=ℂ)) q
    rw [one_pow,←pow_mul,Nat.mul_comm n q,pow_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_left (hreturn n hn) (Nat.cast_nonneg _))
  have hprod := congrArg norm (geom_sum_mul (w^q) n)
  rw [norm_mul] at hprod
  have hupper := ((mul_le_mul_of_nonneg_right hgeo (norm_nonneg (w^q-1))).trans_eq hprod).trans hsharp
  refine ⟨q,hq,hqm,(le_div_iff₀ (by exact_mod_cast hP : 0<(P:ℝ))).mpr ?_⟩
  linarith only [hupper,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hPn : (P:ℝ)≤n) (norm_nonneg (w^q-1))]

noncomputable def recurrenceSize (δ : ℝ) : ℕ := ⌊4896*(1/(δ/2))^4⌋₊+1

theorem small_denominator_of_returns {P L : ℕ} (hP : 0 < P) (hL : 0 < L) (S : Finset ℕ) (hS : S ⊆ Ico P L)
    {δ ε : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) (hdense : δ*(L:ℝ) ≤ S.card)
    (hsmall : (recurrenceSize δ:ℝ)*ε≤1/2) {w : ℂ} (hw : ‖w‖=1) (hreturn : ∀ n∈S, ‖w^n-1‖≤ε) :
    ∃ q : ℕ, 0<q ∧ (q:ℝ) ≤ 4896*(1/(δ/2))^4 ∧ ‖w^q-1‖≤2*(q:ℝ)*ε/P := by
  have hm : 4896*(1/(δ/2))^4 < (recurrenceSize δ:ℝ) := by
    simp only [recurrenceSize,Nat.cast_add,Nat.cast_one]; exact Nat.lt_floor_add_one _
  obtain ⟨q,hq,hqm,hh⟩ := rotation_recurrence hP hL S hS hδ hδ1 hdense hm hsmall hw hreturn
  have h : q ≤ ⌊4896*(1/(δ/2))^4⌋₊ := Nat.le_of_lt_succ hqm
  exact ⟨q,hq,(Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity)),hh⟩

private theorem fiber_collision {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (S : Finset ι) (bucket : ι→κ)
    (Y : Finset κ) (hb : ∀ i∈S, bucket i∈Y) :
    S.card^2 ≤ Y.card*((S ×ˢ S).filter (fun p => bucket p.1=bucket p.2)).card := by
  let T := (S ×ˢ S).filter (fun p => bucket p.1=bucket p.2)
  let G := fun b => S.filter (fun e => bucket e=b)
  have h1 : S.card=∑ b ∈ Y,(G b).card := card_eq_sum_card_fiberwise hb
  have hmap (p : ι×ι) (hp : p∈T) : bucket p.1∈Y := hb p.1 (mem_product.mp (mem_filter.mp hp).1).1
  have hgroup (b : κ) : T.filter (fun p => bucket p.1=b) = G b ×ˢ G b := by
    ext p
    simp only [T,G,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨h₁,h₂⟩,h⟩,he⟩
      exact ⟨⟨h₁,he⟩,h₂,h.symm.trans he⟩
    · rintro ⟨⟨h₁,he⟩,h₂,hf⟩
      exact ⟨⟨⟨h₁,h₂⟩,he.trans hf.symm⟩,he⟩
  have h2 : T.card=∑ b ∈ Y,(G b).card^2 := by
    rw [card_eq_sum_card_fiberwise hmap]
    exact sum_congr rfl (fun b _ => by rw [hgroup,card_product,pow_two])
  have hcs := sum_mul_sq_le_sq_mul_sq (Y) (fun _ => (1:ℕ)) (fun b => (G b).card)
  change S.card^2 ≤ Y.card*T.card
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,←h1,←h2] using hcs

private theorem equal_bucket_pairs {ι : Type*} [DecidableEq ι] (S : Finset ι) (bucket : ι→ℕ)
    {B : ℕ} (hb : ∀ e∈S, bucket e<B) :
    S.card^2 ≤ B*((S ×ˢ S).filter (fun p => bucket p.1=bucket p.2)).card := by
  simpa only [card_range] using fiber_collision S bucket (range B) (fun i hi => mem_range.mpr (hb i hi))

private theorem cell_geometry {a x L : ℕ} (ha : 0 < a) (hL : 0 < L) :
    let k := (x/a)/L
    a*(k*L) ≤ x ∧ x < a*(k*L+L) := by
  let k := (x/a)/L
  have hlo : k*L ≤ x/a := Nat.div_mul_le_self _ _
  have hhi : x/a < k*L+L := by
    have he := Nat.mod_add_div (x/a) L
    have hh := Nat.mod_lt (x/a) hL
    dsimp only [k]; rw [Nat.mul_comm _ L]; omega
  exact ⟨(Nat.mul_le_mul_left a hlo).trans (Nat.mul_div_le ..),by
    simpa only [Nat.mul_comm a] using (Nat.div_lt_iff_lt_mul ha).mp hhi⟩

private theorem cross_products {a c x u L : ℕ} (ha : 0 < a) (hc : 0 < c) (hL : 0 < L)
    (he : (x/a)/L = (u/c)/L) : c*x ≤ a*u+a*c*L := by
  obtain ⟨_,hx⟩ := cell_geometry (x:=x) ha hL
  obtain ⟨hu,_⟩ := cell_geometry (x:=u) hc hL
  rw [he] at hx
  calc
    _ ≤ c*(a*((u/c/L)*L+L)) := Nat.mul_le_mul_left c hx.le
    _ = a*(c*((u/c/L)*L))+a*c*L := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left a hu) _

/-- Selected factor pairs sharing a cofactor cell satisfy both the positional and phase relations. -/
theorem compatible_factor_pairs {X H U j L : ℕ} (hL : 0 < L) (hLX : L≤X) (hHX : H≤X)
    (hscale : H≤2^j*L) (E : Finset ℕ) (hE : E ⊆ Ico X (2*X))
    (t : ℕ→ℕ) (z : ℕ→ℂ) {W η : ℝ} (hη : 0<η) (hηW : η≤W) (hW : Real.log (4*X:ℕ)≤W)
    (ht : ∀ x∈E, t x≤H) (hz : ∀ x∈E, ‖z x‖=1)
    (hlarge : ∀ x∈E, 2*η*((2^j:ℕ):ℝ)*L ≤ ∑ a ∈ divisorBlock U x (t x) j, ‖cofactorSum U x (t x) a (z x)‖) :
    ∃ S : Finset (Σ _x : ↥E,ℕ), ∃ R ⊆ S ×ˢ S, η*((2^j:ℕ):ℝ)*E.card ≤ (4896*(W/(η/2))^4)*W*S.card ∧
      S.card^2 ≤ ((2*X)/(2^j)/L+1)*R.card ∧
      (∀ e∈S, e.2∈divisorBlock U e.1 (t e.1) j ∧ η*L≤‖cofactorSum U e.1 (t e.1) e.2 (z e.1)‖) ∧
      ∀ p ∈ R, let x : ℕ := p.1.1; let a := p.1.2; let u : ℕ := p.2.1; let c := p.2.2
        c*x ≤ a*u+a*c*L ∧ a*u ≤ c*x+a*c*L ∧ ‖(z x)^a-(z u)^c‖ ≤ η/(16*W*L) := by
  obtain ⟨v,S,hS,hdata⟩ := cofactor_shared_centers hL hLX hHX hscale E hE t z hη hηW hW ht hz hlarge
  let k := fun e : Σ _x : ↥E,ℕ => (e.1.val/e.2)/L
  let R := (S ×ˢ S).filter (fun p => k p.1=k p.2)
  have hM : 0 < (2:ℕ)^j := pow_pos (by norm_num) _
  have ha {e : Σ _x : ↥E,ℕ} (he : e∈S) := (mem_Ico.mp (divisorBlock_range (hdata e he).1)).1
  have hK (e : Σ _x : ↥E,ℕ) (he : e∈S) : k e < (2*X)/(2^j)/L+1 := by
    apply Nat.lt_succ_of_le
    apply Nat.div_le_div_right
    have hx := (mem_Ico.mp (hE e.1.property)).2.le
    exact (Nat.div_le_div_right hx).trans (Nat.div_le_div_left (ha he) hM)
  refine ⟨S,R,filter_subset ..,hS,equal_bucket_pairs S k hK,fun e he => ⟨(hdata e he).1,(hdata e he).2.1⟩,?_⟩
  intro p hp
  obtain ⟨hpS,he⟩ := mem_filter.mp hp
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp hpS
  have h₁ := (hdata _ hp₁).2.2.2
  have h₂ := (hdata _ hp₂).2.2.2
  change ‖(z p.1.1)^p.1.2-v (k p.1*L)‖ ≤ _ at h₁
  change ‖(z p.2.1)^p.2.2-v (k p.2*L)‖ ≤ _ at h₂
  rw [he] at h₁
  obtain ⟨ha₁,ha₂⟩ := And.intro (hM.trans_le (ha hp₁)) (hM.trans_le (ha hp₂))
  refine ⟨cross_products ha₁ ha₂ hL he,?_,?_⟩
  · simpa only [Nat.mul_comm p.1.2 p.2.2] using cross_products ha₂ ha₁ hL he.symm
  · have hh := norm_sub_le_norm_sub_add_norm_sub ((z p.1.1)^p.1.2) (v (k p.2*L)) ((z p.2.1)^p.2.2)
    rw [norm_sub_rev (v (k p.2*L))] at hh
    exact hh.trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem phase_ratio_norm {u v : ℂ} (hv : ‖v‖=1) : ‖u/v-1‖ = ‖u-v‖ := by
  have h0 : v≠0 := by intro he; simp [he] at hv
  rw [div_sub_one h0,norm_div,hv,div_one]

private theorem local_power_inverse {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) (k : ℕ)
    (hsmall : (k:ℝ)*‖u-v‖≤1/2) : (k:ℝ)/2*‖u-v‖ ≤ ‖u^k-v^k‖ := by
  let r := u/v
  have hr : ‖r‖=1 := by rw [show r=u/v from rfl,norm_div,hu,hv,div_one]
  have hdist : ‖r-1‖=‖u-v‖ := phase_ratio_norm hv
  have hgeo : (k:ℝ)/2≤‖∑ j∈range k, r^j‖ := by
    have he (j : ℕ) (hj : j∈range k) : ‖r^j-1‖ ≤ 1/2 := by
      have hh := unit_power hr (norm_one (α:=ℂ)) j
      rw [one_pow,hdist] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hj).le) (norm_nonneg _)).trans hsmall)
    simpa only [card_range] using half_card_le_norm he
  have hprod := congrArg norm (geom_sum_mul r k)
  rw [norm_mul] at hprod
  rw [←hdist]
  apply ((mul_le_mul_of_nonneg_right hgeo (norm_nonneg (r-1))).trans_eq hprod).trans_eq
  change ‖(u/v)^k-1‖ = _
  rw [div_pow,phase_ratio_norm (by rw [norm_pow,hv,one_pow])]

private theorem unit_exp_arg (v : ℂ) (hv : ‖v‖=1) : Complex.exp (Complex.I*(v.arg:ℂ))=v := by
  simpa only [hv,Complex.ofReal_one,one_mul,mul_comm Complex.I] using Complex.norm_mul_exp_arg_mul_I v

private theorem unit_argument_bound (v : ℂ) (hv : ‖v‖=1) : |v.arg|≤2*‖v-1‖ := by
  let θ := v.arg
  have hpow : Complex.exp (Complex.I*(θ:ℂ))=v := unit_exp_arg v hv
  have harg : |θ/2|≤Real.pi/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi v) (by norm_num)
  have hs := Real.mul_abs_le_abs_sin harg
  have hden : ‖v-1‖=2*|Real.sin (θ/2)| := by
    rw [←hpow,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change |θ|≤2*‖v-1‖
  calc
    _ = Real.pi*(2/Real.pi*|θ/2|) := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; field_simp [Real.pi_ne_zero]
    _ ≤ Real.pi*|Real.sin (θ/2)| := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
    _ ≤ 4*|Real.sin (θ/2)| := mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg _)
    _ = _ := by rw [hden]; ring

private theorem small_root {v : ℂ} (hv : ‖v‖=1) {k : ℕ} (hk : 0 < k) :
    ∃ b : ℂ, ‖b‖=1 ∧ b^k=v ∧ (k:ℝ)*‖b-1‖ ≤ 2*‖v-1‖ := by
  let θ := v.arg
  let b := Complex.exp (Complex.I*((θ/(k:ℝ):ℝ):ℂ))
  have hkp : 0<(k:ℝ) := by exact_mod_cast hk
  have hpow : Complex.exp (Complex.I*(θ:ℂ))=v := unit_exp_arg v hv
  have hang : |θ|≤2*‖v-1‖ := unit_argument_bound v hv
  refine ⟨b,?_,?_,?_⟩
  · dsimp only [b]; rw [mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I]
  · have hk' : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
    rw [←hpow,show b=Complex.exp (Complex.I*((θ/(k:ℝ):ℝ):ℂ)) from rfl,←Complex.exp_nat_mul]
    congr 1
    push_cast; field_simp [hk']
  · have he := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=θ/(k:ℝ))
    change ‖b-1‖≤_ at he
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hkp] at he
    exact (mul_le_mul_of_nonneg_left he hkp.le).trans ((by field_simp : (k:ℝ)*(|θ|/k)=|θ|).le.trans hang)

/-- Subtracting two column phases removes the base column index. -/
theorem column_difference {a b c : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) {n t h : ℕ} {ε : ℝ}
    (h₀ : ‖a^t-b^n‖≤ε) (h₁ : ‖a^(t+h)-c^n‖≤ε) : ‖a^h-(c/b)^n‖ ≤ 2*ε := by
  have hbn : ‖b^n‖=1 := by rw [norm_pow,hb,one_pow]
  have h0 : b^n≠0 := by intro he; simp [he] at hbn
  rw [div_pow,show a^h-c^n/b^n=(a^h*b^n-c^n)/b^n by rw [sub_div,mul_div_cancel_right₀ _ h0],norm_div,hbn,div_one]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (a^h*a^t) _).trans
  rw [←mul_sub,norm_mul,norm_pow,ha,one_pow,one_mul,norm_sub_rev (b^n),←pow_add,Nat.add_comm h t]
  linarith

/-- A common pair of column phases improves a small row phase by the reciprocal of their spacing. -/
theorem refine_dilations {P L h : ℕ} (hP : 0 < P) (hL : 0 < L) (hLP : L≤2*P) (hh : 0 < h)
    (S : Finset ℕ) (hS : S ⊆ Ico P L) {δ radius ε : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) (hRadius : 0≤radius) (hε : 0≤ε)
    (hdense : δ*(L:ℝ) ≤ S.card) (hsmall : (recurrenceSize δ:ℝ)*((h:ℝ)*radius+ε)≤1/18)
    (f : ℕ→ℂ) (hf : ∀ n∈S, ‖f n‖=1) (hsize : ∀ n∈S, ‖f n-1‖≤radius)
    {v : ℂ} (hv : ‖v‖=1) (hrel : ∀ n∈S, ‖(f n)^h-v^n‖≤ε) :
    ∃ b : ℂ, ‖b‖=1 ∧ ∀ n∈S, ‖f n-b^n‖≤2*ε/h := by
  let e := (h:ℝ)*radius+ε
  have he : 0≤e := by dsimp only [e]; positivity
  have hret (n : ℕ) (hn : n∈S) : ‖v^n-1‖≤e := by
    have hu := unit_power (hf n hn) (norm_one (α:=ℂ)) h
    rw [one_pow] at hu
    have hb := hu.trans (mul_le_mul_of_nonneg_left (hsize n hn) (Nat.cast_nonneg h))
    have hd := norm_sub_le_norm_sub_add_norm_sub (v^n) ((f n)^h) 1
    rw [norm_sub_rev (v^n) ((f n)^h)] at hd
    dsimp only [e]; linarith [hrel n hn]
  have hm : 4896*(1/(δ/2))^4 < (recurrenceSize δ:ℝ) := by
    simp only [recurrenceSize,Nat.cast_add,Nat.cast_one]; exact Nat.lt_floor_add_one _
  obtain ⟨q,hq,hqm,hqv⟩ := rotation_recurrence hP hL S hS hδ hδ1 hdense hm
    (by change (recurrenceSize δ:ℝ)*e≤1/18 at hsmall; linarith) hv hret
  have hqp : 0<(q:ℝ) := by exact_mod_cast hq
  have hhp : 0<(h:ℝ) := by exact_mod_cast hh
  have hPp : 0<(P:ℝ) := by exact_mod_cast hP
  let k := q*h
  have hk : 0 < k := Nat.mul_pos hq hh
  obtain ⟨b,hb,heq,hroot⟩ := small_root (by rw [norm_pow,hv,one_pow] : ‖v^q‖=1) hk
  have hqe : (q:ℝ)*e ≤ 1/18 := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqm.le) he).trans hsmall
  refine ⟨b,hb,?_⟩
  intro n hn
  have hn2 := (mem_Ico.mp (hS hn)).2.le.trans hLP
  have hbn := unit_power hb (norm_one (α:=ℂ)) n
  rw [one_pow] at hbn
  have hd := norm_sub_le_norm_sub_add_norm_sub (f n) 1 (b^n)
  rw [norm_sub_rev 1] at hd
  have hdist := hd.trans (add_le_add (hsize n hn) hbn)
  have hkr : (k:ℝ)=(q:ℝ)*h := Nat.cast_mul ..
  have hroot' : (k:ℝ)*‖b-1‖ ≤ 4*(q:ℝ)*e/P :=
    hroot.trans ((mul_le_mul_of_nonneg_left hqv (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))
  have hnr : (n:ℝ)*((k:ℝ)*‖b-1‖) ≤ 8*(q:ℝ)*e := calc
    _ ≤ (2*(P:ℝ))*(4*(q:ℝ)*e/P) := mul_le_mul (by exact_mod_cast hn2) hroot' (by positivity) (by positivity)
    _ = _ := by field_simp; ring
  have hku : (k:ℝ)*radius ≤ (q:ℝ)*e := by
    rw [hkr]; dsimp only [e]; linarith only [mul_nonneg hqp.le hε]
  have hshort : (k:ℝ)*‖f n-b^n‖≤1/2 := by
    linarith only [mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg k),hnr,hku,hqe]
  have hlow := local_power_inverse (hf n hn) (by rw [norm_pow,hb,one_pow]) k hshort
  have ht := (unit_power (by rw [norm_pow,hf n hn,one_pow] : ‖(f n)^h‖=1) (by rw [norm_pow,hv,one_pow] : ‖v^n‖=1) q).trans
    (mul_le_mul_of_nonneg_left (hrel n hn) hqp.le)
  have hbpow : (b^n)^k=(v^n)^q := by rw [←pow_mul,Nat.mul_comm n k,pow_mul,heq,←pow_mul,Nat.mul_comm q n,pow_mul]
  have hfpower : (f n)^k=((f n)^h)^q := by rw [←pow_mul,Nat.mul_comm h q]
  rw [hbpow,hfpower] at hlow
  apply (le_div_iff₀ hhp).mpr
  have he := hlow.trans ht
  rw [hkr] at he
  have hhq : (q:ℝ)*(‖f n-b^n‖*h) ≤ (q:ℝ)*(2*ε) := by linarith only [he]
  exact le_of_mul_le_mul_left hhq hqp

private theorem close_pairs_count (A : Finset ℕ) (d : ℕ) :
    ((A ×ˢ A).filter (fun p => Nat.dist p.1 p.2 < d)).card ≤ A.card*(2*d) := by
  let R := (A ×ˢ A).filter (fun p => Nat.dist p.1 p.2 < d)
  have hmap (p : ℕ×ℕ) (hp : p∈R) : p.1∈A := (mem_product.mp (mem_filter.mp hp).1).1
  have hrow (n : ℕ) : (R.filter (fun p => p.1=n)).card ≤ 2*d := by
    have hsub : R.filter (fun p => p.1=n) ⊆ {n} ×ˢ Ico (n-d) (n+d) := by
      rintro ⟨u,v⟩ hp
      obtain ⟨hu,he⟩ := mem_filter.mp hp
      have hclose := (mem_filter.mp hu).2
      change u=n at he
      subst u
      change Nat.dist n v < d at hclose
      rw [Nat.dist] at hclose
      exact mem_product.mpr ⟨mem_singleton_self _,mem_Ico.mpr ⟨by omega,by omega⟩⟩
    have hh := card_le_card hsub
    rw [card_product,card_singleton,one_mul,Nat.card_Ico] at hh
    omega
  change R.card≤_
  rw [card_eq_sum_card_fiberwise hmap]
  exact (sum_le_sum (fun n _ => hrow n)).trans_eq (by simp)

private def columnPairs (A : Finset ℕ) (H d : ℕ) := (A ×ˢ A).filter
  (fun p => p.1/H=p.2/H ∧ d≤Nat.dist p.1 p.2)

private theorem columnPairs_lower {A : Finset ℕ} {P H d : ℕ} (hP : 0 < P) (hHP : H≤P)
    (hA : A ⊆ Ico P (2*P)) {δ : ℝ} (hδ : 0<δ) (hsize : δ*(P:ℝ)≤A.card)
    (hd : (d:ℝ) ≤ δ^2*H/24) : δ^2*P*H/4 ≤ (columnPairs A H d).card := by
  let B := (2*P)/H+1
  let pairs := (A ×ˢ A).filter (fun p => p.1/H=p.2/H)
  let E := columnPairs A H d
  let near := (A ×ˢ A).filter (fun p => Nat.dist p.1 p.2<d)
  have hcount : A.card≤P := by
    have h := card_le_card hA
    rw [Nat.card_Ico] at h; omega
  have hcs : A.card^2 ≤ B*pairs.card := equal_bucket_pairs A (fun n => n/H)
    (fun n hn => Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Ico.mp (hA hn)).2.le))
  have hsub : pairs ⊆ E∪near := by
    intro p hp
    obtain ⟨hi,he⟩ := mem_filter.mp hp
    by_cases hs : d≤Nat.dist p.1 p.2
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,he,hs⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,lt_of_not_ge hs⟩)
  have hcost : pairs.card ≤ E.card+P*(2*d) :=
    ((card_le_card hsub).trans (card_union_le E near)).trans (Nat.add_le_add_left
      ((close_pairs_count A d).trans (Nat.mul_le_mul_right _ hcount)) _)
  have hBH : B*H ≤ 3*P := by
    dsimp only [B]; rw [Nat.add_mul,one_mul]; have := Nat.div_mul_le_self (2*P) H; omega
  have hpr : 0<(P:ℝ) := by exact_mod_cast hP
  have hnn : 0 ≤ (E.card:ℝ)+P*(2*(d:ℝ)) := by positivity
  have hnat : A.card^2*H ≤ (3*P)*(E.card+P*(2*d)) := calc
    _ ≤ (B*(E.card+P*(2*d)))*H := Nat.mul_le_mul_right _ (hcs.trans (Nat.mul_le_mul_left _ hcost))
    _ = (B*H)*(E.card+P*(2*d)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hBH
  have hreal : (A.card:ℝ)^2*H ≤ (3*(P:ℝ))*(E.card+P*(2*(d:ℝ))) := by exact_mod_cast hnat
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsize 2) (Nat.cast_nonneg H)
  apply le_of_mul_le_mul_left _ hpr
  have hsmall := mul_le_mul_of_nonneg_left hd (by positivity : 0≤(P:ℝ)^2)
  linarith only [hsq,hreal,hsmall]

private theorem same_cell_distance {a b H : ℕ} (hH : 0 < H) (he : a/H=b/H) : Nat.dist a b<H := by
  have h₁ := Nat.mod_add_div a H
  have h₂ := Nat.mod_add_div b H
  rw [he] at h₁
  rw [Nat.dist]
  have := Nat.mod_lt a hH; have := Nat.mod_lt b hH; omega

/-- Two columns with a prescribed range of separations have many common neighbors in a dense array. -/
theorem common_columns {ι : Type*} [DecidableEq ι] {P H : ℕ} (hP : 0 < P) (hH : 0 < H) (hHP : H≤P)
    (E : Finset ι) (hne : E.Nonempty) (A : ι→Finset ℕ) (hA : ∀ i∈E, A i ⊆ Ico P (2*P))
    {δ : ℝ} (hδ : 0<δ) (hsize : ∀ i∈E, δ*(P:ℝ)≤(A i).card) (hscale : 48≤δ^2*(H:ℝ)) :
    ∃ a ∈ Ico P (2*P), ∃ b ∈ Ico P (2*P), a<b ∧ δ^2*(H:ℝ)/48≤((b-a:ℕ):ℝ) ∧ b-a≤H ∧
      δ^2*E.card ≤ 8*((E.filter (fun i => a∈A i ∧ b∈A i)).card:ℝ) := by
  let d := ⌊δ^2*(H:ℝ)/24⌋₊
  let I := Ico P (2*P)
  let C := columnPairs I H d
  let G := fun i => columnPairs (A i) H d
  let rows := fun p : ℕ×ℕ => E.filter (fun i => p∈G i)
  have hp : 0<(P:ℝ) := by exact_mod_cast hP
  have hh : 0<(H:ℝ) := by exact_mod_cast hH
  have hd : (d:ℝ)≤δ^2*H/24 := Nat.floor_le (by positivity)
  have hlo : δ^2*(H:ℝ)/48 ≤ (d:ℝ) := by have := Nat.lt_floor_add_one (δ^2*(H:ℝ)/24); change _<(d:ℝ)+1 at this; linarith
  have hsub (i : ι) (hi : i∈E) : G i ⊆ C := by
    intro p h
    obtain ⟨hm,he⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hA i hi h₁,hA i hi h₂⟩,he⟩
  have hG (i : ι) (hi : i∈E) : δ^2*P*H/4 ≤ ((G i).card:ℝ) := columnPairs_lower hP hHP (hA i hi) hδ (hsize i hi) hd
  have hC : C.card≤P*(2*H) := by
    have hsub' : C ⊆ (I ×ˢ I).filter (fun p => Nat.dist p.1 p.2 < H) := by
      intro p hp
      obtain ⟨hmem,he, _⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hmem,same_cell_distance hH he⟩
    have h := (card_le_card hsub').trans (close_pairs_count I H)
    have hI : I.card=P := by dsimp [I]; rw [Nat.card_Ico]; omega
    rwa [hI] at h
  have hneC : C.Nonempty := by
    obtain ⟨i,hi⟩ := hne
    have hpos : 0 < (G i).card := by exact_mod_cast (show (0:ℝ)<δ^2*P*H/4 by positivity).trans_le (hG i hi)
    obtain ⟨p,hp⟩ := card_pos.mp hpos
    exact ⟨p,hsub i hi hp⟩
  have hsum : (∑ i ∈ E,(G i).card) = ∑ p ∈ C,(rows p).card := by
    calc
      _ = ∑ i ∈ E,∑ p ∈ C, if p∈G i then 1 else 0 := by
        apply sum_congr rfl
        intro i hi
        have he : C.filter (fun p => p∈G i)=G i := by ext p; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h => hsub i hi h
        rw [←sum_filter,he]; simp
      _ = _ := by rw [sum_comm]; apply sum_congr rfl; intro p _; rw [←sum_filter]; simp [rows]
  obtain ⟨p,hpC,hmax⟩ := C.exists_max_image (fun p => (rows p).card) hneC
  have htotal : E.card*(δ^2*P*H/4) ≤ (C.card:ℝ)*(rows p).card := calc
    _ = ∑ _i ∈ E,δ^2*P*H/4 := by simp
    _ ≤ ∑ i ∈ E,((G i).card:ℝ) := sum_le_sum hG
    _ = ∑ a ∈ C,((rows a).card:ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _a ∈ C,((rows p).card:ℝ) := sum_le_sum (fun a ha => Nat.cast_le.mpr (hmax a ha))
    _ = _ := by simp
  have hn : δ^2*E.card ≤ 8*((rows p).card:ℝ) := by
    have hbound := htotal.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC) (Nat.cast_nonneg _))
    push_cast at hbound
    apply le_of_mul_le_mul_right _ (mul_pos hp hh)
    linarith only [hbound]
  obtain ⟨hpi,hcell,hdist⟩ := mem_filter.mp hpC
  obtain ⟨h₁,h₂⟩ := mem_product.mp hpi
  have hpos : 0 < Nat.dist p.1 p.2 := by
    have hr := hlo.trans (Nat.cast_le.mpr hdist : (d:ℝ)≤Nat.dist p.1 p.2)
    exact_mod_cast (show (0:ℝ)<δ^2*H/48 by positivity).trans_le hr
  have hhgap := same_cell_distance hH hcell
  have hrows : rows p = E.filter (fun i => p.1∈A i ∧ p.2∈A i) := by
    ext i
    simp [rows,G,columnPairs,hcell,hdist]
  rw [hrows] at hn
  rcases le_total p.1 p.2 with h | h
  · rw [Nat.dist_eq_sub_of_le h] at hpos hhgap hdist
    exact ⟨p.1,h₁,p.2,h₂,by omega,hlo.trans (Nat.cast_le.mpr hdist),hhgap.le,hn⟩
  · rw [Nat.dist_eq_sub_of_le_right h] at hpos hhgap hdist
    exact ⟨p.2,h₂,p.1,h₁,by omega,hlo.trans (Nat.cast_le.mpr hdist),hhgap.le,by simpa only [and_comm] using hn⟩

/-- A dense family of column relations yields a first common linear phase after a small integral dilation. -/
theorem first_dilation_fit {P H : ℕ} (hP : 0 < P) (hH : 0 < H) (hHP : H≤P)
    (E : Finset ℕ) (hne : E.Nonempty) (A : ℕ→Finset ℕ) (hA : ∀ n∈E, A n ⊆ Ico P (2*P))
    {δ ε : ℝ} (hδ : 0<δ) (hsize : ∀ n∈E, δ*(P:ℝ)≤(A n).card) (hscale : 48≤δ^2*(H:ℝ))
    (f g : ℕ→ℂ) (hf : ∀ n, ‖f n‖=1) (hg : ∀ n, ‖g n‖=1)
    (hrel : ∀ n∈E, ∀ a∈A n, ‖(f n)^a-(g a)^n‖≤ε) :
    ∃ S ⊆ E, δ^2*E.card≤8*(S.card:ℝ) ∧ ∃ k : ℕ, 0 < k ∧ δ^2*(H:ℝ)/48 ≤ k ∧ k≤H ∧
      ∃ v : ℂ, ‖v‖=1 ∧ ∀ n∈S, ‖(f n)^k-v^n‖≤2*ε := by
  obtain ⟨a,_,b,_,hab,hl,hh,hcount⟩ := common_columns hP hH hHP E hne A hA hδ hsize hscale
  let S := E.filter (fun n => a∈A n ∧ b∈A n)
  refine ⟨S,filter_subset ..,hcount,b-a,by omega,hl,hh,g b/g a,by rw [norm_div,hg,hg,div_one],?_⟩
  intro n hn
  obtain ⟨hE,ha,hb⟩ := mem_filter.mp hn
  apply column_difference (hf n) (hg a) (hrel n hE a ha)
  rw [show a+(b-a)=b by omega]
  exact hrel n hE b hb

/-- A positive-density refinement step for the degree-one monomial relation. -/
theorem dilation_fit_step {P H q : ℕ} (hP : 0 < P) (hH : 0 < H) (hHP : H≤P)
    (E : Finset ℕ) (hne : E.Nonempty) (hE : E ⊆ Ico P (2*P)) (A : ℕ→Finset ℕ)
    (hA : ∀ n∈E, A n ⊆ Ico P (2*P)) {δ η ε radius : ℝ} (hδ : 0<δ) (hη : 0<η) (hη1 : η≤1)
    (hε : 0≤ε) (hRadius : 0≤radius) (hsize : ∀ n∈E, δ*(P:ℝ)≤(A n).card) (hscale : 48≤δ^2*(H:ℝ))
    (hdensity : η*2*P ≤ δ^2*E.card/8) (hsmall : (recurrenceSize η:ℝ)*((H:ℝ)*radius+2*q*ε)≤1/18)
    (f g : ℕ→ℂ) (hf : ∀ n, ‖f n‖=1) (hg : ∀ n, ‖g n‖=1) {w : ℂ} (hw : ‖w‖=1)
    (hrel : ∀ n∈E, ∀ a∈A n, ‖(f n)^a-(g a)^n‖≤ε) (hold : ∀ n∈E, ‖(f n)^q-w^n‖≤radius) :
    ∃ S ⊆ E, δ^2*E.card≤8*(S.card:ℝ) ∧ ∃ v : ℂ, ‖v‖=1 ∧
      ∀ n∈S, ‖(f n)^q-v^n‖ ≤ 192*q*ε/(δ^2*H) := by
  obtain ⟨S,hSE,hcount,k,hk,hlo,hhi,u,hu,hpair⟩ :=
    first_dilation_fit hP hH hHP E hne A hA hδ hsize hscale f g hf hg hrel
  let F := fun n : ℕ => (f n)^q/w^n
  let b := u^q/w^k
  have hF (n : ℕ) : ‖F n‖=1 := by simp only [F,norm_div,norm_pow,hf,hw,one_pow,div_one]
  have hb : ‖b‖=1 := by simp only [b,norm_div,norm_pow,hu,hw,one_pow,div_one]
  have hsame {a : ℂ} (r s : ℕ) : (a^r)^s=(a^s)^r := by rw [←pow_mul,Nat.mul_comm r s,pow_mul]
  have hpairs (n : ℕ) (hn : n∈S) : ‖(F n)^k-b^n‖ ≤ 2*q*ε := by
    have he := (unit_power (by rw [norm_pow,hf,one_pow] : ‖(f n)^k‖=1) (by rw [norm_pow,hu,one_pow] : ‖u^n‖=1) q).trans
      (mul_le_mul_of_nonneg_left (hpair n hn) (Nat.cast_nonneg q))
    simp only [F,b,div_pow]
    rw [hsame (a:=w) k n,←sub_div,norm_div,norm_pow,norm_pow,hw,one_pow,one_pow,div_one,
      hsame (a:=f n) q k,hsame (a:=u) q n]
    linarith only [he]
  have hbudget : (recurrenceSize η:ℝ)*((k:ℝ)*radius+2*q*ε)≤1/18 := by
    apply le_trans _ hsmall
    exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hhi) hRadius) _) (Nat.cast_nonneg _)
  have hdense : η*((2*P:ℕ):ℝ) ≤ S.card := by push_cast; linarith only [hdensity,hcount]
  have hmu (n : ℕ) (hn : n∈S) : ‖F n-1‖≤radius :=
    (phase_ratio_norm (by rw [norm_pow,hw,one_pow] : ‖w^n‖=1)).le.trans (hold n (hSE hn))
  obtain ⟨v,hv,hfit⟩ := refine_dilations hP (by omega : 0 < 2*P) le_rfl hk S (hSE.trans hE)
    hη hη1 hRadius (by positivity : 0≤2*(q:ℝ)*ε) hdense hbudget F (fun n _ => hF n) hmu hb hpairs
  refine ⟨S,hSE,hcount,w*v,by rw [norm_mul,hw,hv,mul_one],?_⟩
  intro n hn
  have hw0 : w^n≠0 := by
    have hh : ‖w^n‖=1 := by rw [norm_pow,hw,one_pow]
    exact fun he => by simp [he] at hh
  have he : (f n)^q-(w*v)^n = (F n-v^n)*w^n := by
    rw [sub_mul,show F n=(f n)^q/w^n from rfl,div_mul_cancel₀ _ hw0,mul_pow,mul_comm (v^n) (w^n)]
  rw [he,norm_mul,norm_pow,hw,one_pow,mul_one]
  apply (hfit n hn).trans
  apply (div_le_div_iff₀ (by exact_mod_cast hk : 0<(k:ℝ)) (by positivity : 0<δ^2*(H:ℝ))).mpr
  linarith only [mul_le_mul_of_nonneg_right hlo (mul_nonneg (Nat.cast_nonneg q) hε)]

private theorem successive_scales {P M : ℕ} (hM : 0 < M) (hMP : M≤P) (i : ℕ) :
    M ≤ min P (M^(i+1)) ∧ min P (M^(i+1)) ≤ M*min P (M^i) := by
  have hm : M≤M^(i+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hM (show 1 ≤ i+1 by omega)
  refine ⟨le_min hMP hm,?_⟩
  by_cases h : P≤M^i
  · rw [min_eq_left h]
    exact (min_le_left ..).trans (Nat.le_mul_of_pos_left P hM)
  · rw [min_eq_right (le_of_not_ge h)]
    exact (min_le_right ..).trans_eq (by rw [pow_succ,Nat.mul_comm])

/-- Iterating the two-column improvement reaches the reciprocal of the full scale. -/
theorem row_alignment {P M H₀ d : ℕ} (hP : 0 < P) (h₀ : 0 < H₀) (h₀M : H₀≤M) (hMP : M≤P)
    (hreach : P≤M^d) (E : Finset ℕ) (hne : E.Nonempty) (hE : E ⊆ Ico P (2*P))
    (A : ℕ→Finset ℕ) (hA : ∀ n∈E, A n ⊆ Ico P (2*P)) {δ η ε : ℝ} (hδ : 0<δ) (hδ1 : δ≤1)
    (hη : 0<η) (hη1 : η≤1) (hε : 0≤ε) (hsize : ∀ n∈E, δ*(P:ℝ)≤(A n).card)
    (hscale : 48≤δ^2*(H₀:ℝ)) (hdensity : η*2*P ≤ (δ^2/8)^(d+1)*E.card)
    (hbudget : (recurrenceSize η:ℝ)*(194*H₀*M*ε/δ^2)≤1/18)
    (f g : ℕ→ℂ) (hf : ∀ n, ‖f n‖=1) (hg : ∀ n, ‖g n‖=1)
    (hrel : ∀ n∈E, ∀ a∈A n, ‖(f n)^a-(g a)^n‖≤ε) :
    ∃ q : ℕ, 0<q ∧ q≤H₀ ∧ ∃ S ⊆ E, (δ^2/8)^(d+1)*E.card ≤ (S.card:ℝ) ∧
      ∃ w : ℂ, ‖w‖=1 ∧ ∀ n∈S, ‖(f n)^q-w^n‖ ≤ 192*q*ε/(δ^2*P) := by
  let γ := δ^2/8
  let scale := fun i : ℕ => min P (M^i)
  have hM : 0 < M := h₀.trans_le h₀M
  have hM1 : 1≤(M:ℝ) := by exact_mod_cast hM
  have hd1 : δ^2≤1 := pow_le_one₀ hδ.le hδ1
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hγ1 : γ≤1 := by dsimp [γ]; linarith
  have hEpos : 0<(E.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  obtain ⟨B,hBE,hB,q,hq,_,hq₀,w,hw,hbase⟩ :=
    first_dilation_fit hP h₀ (h₀M.trans hMP) E hne A hA hδ hsize hscale f g hf hg hrel
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast hq
  refine ⟨q,hq,hq₀,?_⟩
  have loop (i : ℕ) : i≤d → ∃ S ⊆ E, γ^(i+1)*E.card ≤ (S.card:ℝ) ∧
      ∃ v : ℂ, ‖v‖=1 ∧ ∀ n∈S, ‖(f n)^q-v^n‖ ≤ 192*q*ε/(δ^2*scale i) := by
    induction i with
    | zero =>
      intro _
      refine ⟨B,hBE,by dsimp [γ]; linarith only [hB],w,hw,?_⟩
      intro n hn
      have hs0 : scale 0=1 := by simp only [scale,pow_zero,min_eq_right (show 1≤P by omega)]
      rw [hs0,Nat.cast_one,mul_one]
      apply (hbase n hn).trans
      apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
      have hh := mul_le_mul_of_nonneg_left hd1 (mul_nonneg (by norm_num : (0:ℝ)≤2) hε)
      linarith only [hh,mul_le_mul_of_nonneg_right hq1 hε,hε]
    | succ i ih =>
      intro hi
      obtain ⟨S,hSE,hs,v,hv,hfit⟩ := ih (by omega)
      have hsp : 0 < scale i := lt_min hP (pow_pos hM _)
      have hsp' : 0<(scale i:ℝ) := by exact_mod_cast hsp
      obtain ⟨hMN,hNM⟩ := successive_scales hM hMP i
      have hN : 0 < scale (i+1) := hM.trans_le hMN
      have hneS : S.Nonempty := card_pos.mp (by exact_mod_cast (mul_pos (pow_pos hγ _) hEpos).trans_le hs)
      have hnewscale := hscale.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h₀M.trans hMN)) (sq_nonneg δ))
      have hden : η*2*P ≤ δ^2*S.card/8 := calc
        _ ≤ γ^(d+1)*E.card := hdensity
        _ ≤ γ^((i+1)+1)*E.card := mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hγ.le hγ1 (by omega)) (Nat.cast_nonneg _)
        _ = γ*(γ^(i+1)*E.card) := by rw [pow_succ]; ring
        _ ≤ γ*S.card := mul_le_mul_of_nonneg_left hs hγ.le
        _ = _ := by dsimp only [γ]; ring
      let err := 192*(q:ℝ)*ε/(δ^2*scale i)
      have herr : 0≤err := by dsimp only [err]; positivity
      have hr : (scale (i+1):ℝ)/(scale i) ≤ M := (div_le_iff₀ hsp').mpr (by exact_mod_cast hNM)
      have hcost : (scale (i+1):ℝ)*err+2*q*ε ≤ 194*H₀*M*ε/δ^2 := calc
        _ = (192*q*ε/δ^2)*((scale (i+1):ℝ)/scale i)+2*q*ε := by dsimp only [err]; ring
        _ ≤ (192*q*ε/δ^2)*M + (2*q*ε)*((M:ℝ)/δ^2) := add_le_add
          (mul_le_mul_of_nonneg_left hr (by positivity)) (le_mul_of_one_le_right (by positivity)
            ((one_le_div (sq_pos_of_pos hδ)).mpr (hd1.trans hM1)))
        _ = 194*q*M*ε/δ^2 := by ring
        _ ≤ _ := by gcongr
      obtain ⟨S',hSS,hC,v',hv',hfit'⟩ := dilation_fit_step hP hN (min_le_left ..) S hneS (hSE.trans hE) A
        (fun n hn => hA n (hSE hn)) hδ hη hη1 hε herr (fun n hn => hsize n (hSE hn)) hnewscale hden
        ((mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)).trans hbudget) f g hf hg hv
        (fun n hn => hrel n (hSE hn)) hfit
      refine ⟨S',hSS.trans hSE,?_,v',hv',hfit'⟩
      have hprod := mul_le_mul_of_nonneg_left hs hγ.le
      change γ^((i+1)+1)*E.card≤(S'.card:ℝ)
      rw [pow_succ]
      change δ^2*S.card≤8*(S'.card:ℝ) at hC
      change γ^(i+1)*γ*E.card≤(S'.card:ℝ)
      have hout : γ*S.card≤(S'.card:ℝ) := by dsimp only [γ]; linarith only [hC]
      linarith only [hprod,hout]
  simpa only [scale,min_eq_left hreach] using loop d le_rfl

/-- A single further denominator aligns the column phases and preserves many of the original incidences. -/
theorem column_alignment {P q : ℕ} (hP : 0 < P) (S : Finset ℕ) (hne : S.Nonempty) (hS : S ⊆ Ico P (2*P))
    (A : ℕ→Finset ℕ) (hA : ∀ n∈S, A n ⊆ Ico P (2*P)) {δ η ε err : ℝ} (hδ : 0<δ)
    (hη : 0<η) (hη1 : η≤1) (hsize : ∀ n∈S, δ*(P:ℝ)≤(A n).card)
    (hdensity : η*2*P ≤ δ*S.card/2) (hbudget : (recurrenceSize η:ℝ)*(q*ε+2*err)≤1/2)
    (f g : ℕ→ℂ) (hf : ∀ n, ‖f n‖=1) (hg : ∀ n, ‖g n‖=1) {w : ℂ} (hw : ‖w‖=1)
    (hrel : ∀ n∈S, ∀ t∈A n, ‖(f n)^t-(g t)^n‖≤ε) (hrow : ∀ n∈S, ‖(f n)^q-w^n‖≤err/P) :
    ∃ k : ℕ, 0 < k ∧ k < recurrenceSize η ∧ ∃ T ⊆ Ico P (2*P),
      δ*P*S.card ≤ 2*(recurrenceSize η:ℝ)*∑ t ∈ T,((S.filter (fun n => t∈A n)).card:ℝ) ∧
      (∀ n∈S, ‖(f n)^(q*k)-(w^k)^n‖ ≤ k*err/P) ∧
      ∀ t∈T, ‖(g t)^(q*k)-(w^k)^t‖ ≤ 2*k*(q*ε+2*err)/P := by
  let I := Ico P (2*P)
  let rows := fun t => S.filter (fun n => t∈A n)
  let rich := I.filter (fun t => η*((2*P:ℕ):ℝ)≤(rows t).card)
  have hp : 0<(P:ℝ) := by exact_mod_cast hP
  have hs : 0<(S.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have hI : I.card=P := by dsimp only [I]; rw [Nat.card_Ico]; omega
  have count : (∑ n ∈ S,((A n).card:ℝ))=∑ t ∈ I,((rows t).card:ℝ) := by
    calc
      _ = ∑ n ∈ S,∑ t ∈ I, if t∈A n then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro n hn
        have he : I.filter (fun t => t∈A n)=A n := by
          ext t; simp only [mem_filter,and_iff_right_iff_imp]; exact fun ht => hA n hn ht
        rw [←sum_filter,he]; simp
      _ = _ := by rw [sum_comm]; apply sum_congr rfl; intro t _; rw [←sum_filter]; simp [rows]
  have htot : (S.card:ℝ)*(δ*P) ≤ ∑ t ∈ I,((rows t).card:ℝ) := by
    rw [←count]
    exact (by simp : (S.card:ℝ)*(δ*P)=∑ _n ∈ S,δ*P).le.trans (sum_le_sum hsize)
  have hthin : (∑ t ∈ I \ rich,((rows t).card:ℝ)) ≤ (P:ℝ)*(δ*S.card/2) := by
    have hcard : (I \ rich).card≤P := (card_le_card sdiff_subset).trans_eq hI
    calc _ ≤ ∑ _t ∈ I \ rich,δ*S.card/2 := by
            apply sum_le_sum
            intro t ht
            obtain ⟨hI,ho⟩ := mem_sdiff.mp ht
            have hl : ((rows t).card:ℝ)<η*((2*P:ℕ):ℝ) := lt_of_not_ge (fun h => ho (mem_filter.mpr ⟨hI,h⟩))
            push_cast at hl; linarith only [hl,hdensity]
         _ = ((I \ rich).card:ℝ)*(δ*S.card/2) := by simp
         _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
  have hsplit := sum_sdiff (f:=fun t => ((rows t).card:ℝ)) (show rich ⊆ I from filter_subset ..)
  have hrich : (δ*P*S.card)/2 ≤ ∑ t ∈ rich,((rows t).card:ℝ) := by linarith only [hsplit,htot,hthin]
  have hneR : rich.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hrich
    exact (not_le_of_gt (show 0<δ*(P:ℝ)*S.card/2 by positivity)) hrich
  let m := recurrenceSize η
  have hm : 4896*(1/(η/2))^4 < (m:ℝ) := by
    simp only [m,recurrenceSize,Nat.cast_add,Nat.cast_one]; exact Nat.lt_floor_add_one _
  let u := fun t : ℕ => (g t)^q/w^t
  have hpow (a : ℂ) (n t : ℕ) : (a^n)^t=(a^t)^n := by rw [←pow_mul,Nat.mul_comm n t,pow_mul]
  have hu (t : ℕ) : ‖u t‖=1 := by simp only [u,norm_div,norm_pow,hg,hw,one_pow,div_one]
  have hreturn (t : ℕ) (ht : t∈rich) (n : ℕ) (hn : n∈rows t) : ‖(u t)^n-1‖≤q*ε+2*err := by
    obtain ⟨hnS,hnA⟩ := mem_filter.mp hn
    have htP := (mem_Ico.mp (mem_filter.mp ht).1).2.le
    simp only [u,div_pow]
    rw [phase_ratio_norm (by simp only [norm_pow,hw,one_pow]),hpow (g t) q n,hpow w t n]
    have hl := unit_power (by rw [norm_pow,hg,one_pow] : ‖(g t)^n‖=1) (by rw [norm_pow,hf,one_pow] : ‖(f n)^t‖=1) q
    rw [norm_sub_rev ((g t)^n) ((f n)^t)] at hl
    have he := hl.trans (mul_le_mul_of_nonneg_left (hrel n hnS t hnA) (Nat.cast_nonneg q))
    have hh := (unit_power (by rw [norm_pow,hf,one_pow] : ‖(f n)^q‖=1) (by rw [norm_pow,hw,one_pow] : ‖w^n‖=1) t).trans
      (mul_le_mul (by exact_mod_cast htP : (t:ℝ)≤2*P) (hrow n hnS) (norm_nonneg _) (by positivity))
    rw [hpow (f n) t q] at he
    apply (norm_sub_le_norm_sub_add_norm_sub _ (((f n)^q)^t) _).trans
    exact (add_le_add he hh).trans_eq (by field_simp)
  have choose_q (t : ↥rich) := rotation_recurrence hP (by omega : 0 < 2*P) (rows t)
    ((filter_subset ..).trans hS) hη hη1 (mem_filter.mp t.property).2 hm hbudget (hu t) (hreturn t t.property)
  choose k hk hkm hkfit using choose_q
  let W := fun t : ↥rich => ((rows t.val).card:ℝ)
  let Y := rich.attach.image k
  let mass := fun a : ℕ => ∑ t ∈ rich.attach.filter (fun t => k t=a), W t
  have hY : Y.Nonempty := by obtain ⟨t,ht⟩ := hneR; exact ⟨k ⟨t,ht⟩,mem_image_of_mem k (mem_attach _ _)⟩
  obtain ⟨a,ha,hmax⟩ := Y.exists_max_image mass hY
  have hkey : Y ⊆ range m := by
    intro i hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hkm t)
  have hYcard : Y.card ≤ m := (card_le_card hkey).trans_eq (card_range m)
  have hpartition : (∑ i∈Y,mass i)=∑ t∈rich,((rows t).card:ℝ) := by
    change (∑ i∈Y,∑ t∈rich.attach.filter (fun t => k t=i), W t) = _
    rw [sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem k ht) W]
    exact sum_attach rich (fun t : ℕ => ((rows t).card:ℝ))
  have hmass : (δ*P*S.card)/2 ≤ (m:ℝ)*mass a := calc
    _ ≤ _ := hrich.trans_eq hpartition.symm
    _ ≤ ∑ _i∈Y,mass a := sum_le_sum hmax
    _ = (Y.card:ℝ)*mass a := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hYcard) (sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  let L := rich.attach.filter (fun t => k t=a)
  let T := L.image Subtype.val
  have hsub : T ⊆ I := by
    intro t ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp j.property).1
  have hT : (∑ t∈T,((rows t).card:ℝ))=mass a := sum_image (fun _ _ _ _ h => Subtype.ext h)
  obtain ⟨s,_,hskey⟩ := mem_image.mp ha
  refine ⟨a,hskey ▸ hk s,hskey ▸ hkm s,T,hsub,?_,?_,?_⟩
  · change δ*P*S.card≤2*(m:ℝ)*(∑ t∈T,((rows t).card:ℝ))
    rw [hT]; linarith only [hmass]
  · intro n hn
    rw [pow_mul,hpow w a n]
    exact ((unit_power (by rw [norm_pow,hf,one_pow]) (by rw [norm_pow,hw,one_pow]) a).trans
      (mul_le_mul_of_nonneg_left (hrow n hn) (Nat.cast_nonneg a))).trans_eq (by ring)
  · intro t ht
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
    have hfit := hkfit r
    rw [(mem_filter.mp hr).2] at hfit
    simp only [u,div_pow] at hfit
    rw [phase_ratio_norm (by simp only [norm_pow,hw,one_pow])] at hfit
    simpa only [pow_mul,hpow w a r.val] using hfit

private theorem dense_rows {P : ℕ} (hP : 0 < P) (A : ℕ→Finset ℕ)
    (hA : ∀ n∈Ico P (2*P), A n ⊆ Ico P (2*P)) {δ : ℝ} (hδ : 0<δ)
    (hdense : 2*δ*(P:ℝ)^2 ≤ ∑ n ∈ Ico P (2*P), ((A n).card:ℝ)) :
    ∃ E ⊆ Ico P (2*P), δ*(P:ℝ) ≤ E.card ∧ ∀ n∈E, δ*(P:ℝ)≤(A n).card := by
  let I := Ico P (2*P)
  let E := I.filter (fun n => δ*(P:ℝ)≤(A n).card)
  have hI : I.card=P := by dsimp only [I]; rw [Nat.card_Ico]; omega
  have hE : E ⊆ I := filter_subset ..
  have hthin : (∑ n ∈ I \ E, ((A n).card:ℝ)) ≤ (P:ℝ)*(δ*P) := by
    have hs : (I \ E).card≤P := (card_le_card sdiff_subset).trans_eq hI
    calc _ ≤ ∑ _n ∈ I \ E,δ*P := sum_le_sum (fun n hn =>
            (lt_of_not_ge (fun h => (mem_sdiff.mp hn).2 (mem_filter.mpr ⟨(mem_sdiff.mp hn).1,h⟩))).le)
         _ = ((I \ E).card:ℝ)*(δ*P) := by simp
         _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)
  have hlarge : (∑ n∈E,((A n).card:ℝ)) ≤ (E.card:ℝ)*P := calc
    _ ≤ ∑ _n ∈ E,(P:ℝ) := sum_le_sum (fun n hn => Nat.cast_le.mpr ((card_le_card (hA n (hE hn))).trans_eq hI))
    _ = _ := by simp
  have he := sum_sdiff (f:=fun n => ((A n).card:ℝ)) hE
  refine ⟨E,hE,?_,fun n hn => (mem_filter.mp hn).2⟩
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hP : (0:ℝ)<P)
  change 2*δ*(P:ℝ)^2 ≤ ∑ n∈I,((A n).card:ℝ) at hdense
  linarith only [he,hdense,hthin,hlarge]

/-- Quantitative alignment of two systems of linear phases on a dense set of dilations. -/
theorem monomial_alignment {P M H₀ d : ℕ} (hP : 0 < P) (h₀ : 0 < H₀) (h₀M : H₀≤M) (hMP : M≤P)
    (hreach : P≤M^d) (A : ℕ→Finset ℕ) (hA : ∀ n∈Ico P (2*P), A n ⊆ Ico P (2*P))
    {δ η ε : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1) (hε : 0≤ε)
    (hdense : 2*δ*(P:ℝ)^2 ≤ ∑ n ∈ Ico P (2*P), ((A n).card:ℝ)) (hscale : 48≤δ^2*(H₀:ℝ))
    (hdensity : 4*η ≤ δ*((δ^2/8)^(d+1)*δ)) (hbudget : (recurrenceSize η:ℝ)*(194*H₀*M*ε/δ^2)≤1/18)
    (f g : ℕ→ℂ) (hf : ∀ n, ‖f n‖=1) (hg : ∀ n, ‖g n‖=1)
    (hrel : ∀ n∈Ico P (2*P), ∀ a∈A n, ‖(f n)^a-(g a)^n‖≤ε) :
    ∃ Q : ℕ, 0<Q ∧ Q≤H₀*recurrenceSize η ∧ ∃ v : ℂ, ‖v‖=1 ∧ ∃ S ⊆ Ico P (2*P), ∃ T ⊆ Ico P (2*P),
      δ^2*(δ^2/8)^(d+1)*(P:ℝ)^2 ≤ 2*(recurrenceSize η:ℝ)*∑ t∈T,((S.filter (fun n => t∈A n)).card:ℝ) ∧
      (∀ n∈S, ‖(f n)^Q-v^n‖≤770*Q*ε/(δ^2*P)) ∧ ∀ t∈T, ‖(g t)^Q-v^t‖≤770*Q*ε/(δ^2*P) := by
  let γ := (δ^2/8)^(d+1)
  let b := γ*δ
  have hγ : 0<γ := by dsimp only [γ]; positivity
  have hb : 0<b := mul_pos hγ hδ
  have hPp : 0<(P:ℝ) := by exact_mod_cast hP
  have hM : 1≤(M:ℝ) := by exact_mod_cast (h₀.trans_le h₀M)
  have hd2 : 0<δ^2 := sq_pos_of_pos hδ
  have hd21 : δ^2≤1 := pow_le_one₀ hδ.le hδ1
  obtain ⟨E,hE,hEcount,hdegree⟩ := dense_rows hP A hA hδ hdense
  have hEne : E.Nonempty := card_pos.mp (by exact_mod_cast (mul_pos hδ hPp).trans_le hEcount)
  have hsource : b*P ≤ γ*E.card := by
    dsimp only [b]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hEcount hγ.le
  have hrowDen : η*2*P ≤ γ*E.card := by
    apply le_trans _ hsource
    apply mul_le_mul_of_nonneg_right _ hPp.le
    change 4*η≤δ*b at hdensity
    linarith only [hdensity,mul_le_of_le_one_left hb.le hδ1,hη.le]
  obtain ⟨q,hq,hq₀,S,hSE,hScard,w,hw,hfit⟩ := row_alignment hP h₀ h₀M hMP hreach E hEne hE A
    (fun n hn => hA n (hE hn)) hδ hδ1 hη hη1 hε hdegree hscale hrowDen hbudget f g hf hg
    (fun n hn => hrel n (hE hn))
  have hs : b*P ≤ (S.card:ℝ) := hsource.trans hScard
  have hSne : S.Nonempty := card_pos.mp (by exact_mod_cast (mul_pos hb hPp).trans_le hs)
  have hcolDen : η*2*P ≤ δ*S.card/2 := by
    change 4*η≤δ*b at hdensity
    linarith only [mul_le_mul_of_nonneg_right hdensity hPp.le,mul_le_mul_of_nonneg_left hs hδ.le]
  let err := 192*(q:ℝ)*ε/δ^2
  have hsl : (q:ℝ)*ε ≤ q*ε/δ^2 := (le_div_iff₀ hd2).mpr (mul_le_of_le_one_right (by positivity) hd21)
  have hsum : (q:ℝ)*ε+2*err ≤ 385*q*ε/δ^2 :=
    (add_le_add hsl (le_refl (2*err))).trans_eq (by dsimp only [err]; ring)
  have hqM : (q:ℝ)≤(H₀:ℝ)*M := (Nat.cast_le.mpr hq₀).trans (le_mul_of_one_le_right (Nat.cast_nonneg H₀) hM)
  have hcb : (recurrenceSize η:ℝ)*(q*ε+2*err)≤1/2 := by
    have hh : 385*(q:ℝ)*ε/δ^2 ≤ 2*(194*H₀*M*ε/δ^2) := by
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (by norm_num : (385:ℝ)≤388) hqM (Nat.cast_nonneg q) (by norm_num)) hε) hd2.le).trans_eq
      ring
    have h := mul_le_mul_of_nonneg_left (hsum.trans hh) (Nat.cast_nonneg (α:=ℝ) (recurrenceSize η))
    linarith only [h,hbudget]
  obtain ⟨k,hk,hkm,T,hT,hcount,hrow,hcol⟩ := column_alignment hP S hSne (hSE.trans hE) A
    (fun n hn => hA n (hE (hSE hn))) hδ hη hη1 (fun n hn => hdegree n (hSE hn)) hcolDen hcb f g hf hg hw
    (fun n hn => hrel n (hE (hSE hn))) (fun n hn => (hfit n hn).trans_eq (by dsimp only [err]; ring))
  refine ⟨q*k,Nat.mul_pos hq hk,Nat.mul_le_mul hq₀ hkm.le,w^k,by rw [norm_pow,hw,one_pow],S,hSE.trans hE,T,hT,?_,?_,?_⟩
  · apply le_trans _ hcount
    have he := mul_le_mul_of_nonneg_left hs (mul_nonneg hδ.le hPp.le)
    dsimp only [b,γ] at he
    linarith only [he]
  · intro n hn
    apply (hrow n hn).trans
    dsimp only [err]; rw [Nat.cast_mul]
    calc _ = 192*((q:ℝ)*k)*ε/(δ^2*P) := by ring
         _ ≤ _ := by gcongr; norm_num
  · intro t ht
    apply (hcol t ht).trans
    rw [Nat.cast_mul]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity : 0≤2*(k:ℝ))) hPp.le).trans_eq (by ring)

private theorem recurrence_size_upper {Z : ℝ} (hZ : 78337≤Z) : (recurrenceSize (1/Z):ℝ)≤Z^5 := by
  have hz : 0<Z := by linarith
  have hz1 : 1≤Z := by linarith
  have hp : 1/((1/Z)/2) = 2*Z := by field_simp
  have heq : 4896*(1/((1/Z)/2))^4 = 78336*Z^4 := by rw [hp]; ring
  simp only [recurrenceSize,Nat.cast_add,Nat.cast_one,heq]
  have hfloor := Nat.floor_le (by positivity : 0≤78336*Z^4)
  calc _ ≤ 78337*Z^4 := by linarith only [hfloor,one_le_pow₀ hz1 (n:=4)]
       _ ≤ Z*Z^4 := mul_le_mul_of_nonneg_right hZ (pow_nonneg hz.le _)
       _ = _ := by ring

set_option maxHeartbeats 650000 in
/-- The full degree-one alignment estimate for logarithmic density and a power saving in the phase tolerance. -/
theorem polylog_monomial_alignment (A d : ℕ) (hd : 0 < d) :
    ∃ B : ℕ, ∀ᶠ P : ℕ in Filter.atTop, ∀ rows : ℕ→Finset ℕ, (∀ n∈Ico P (2*P), rows n ⊆ Ico P (2*P)) →
      (P:ℝ)^2/(Real.log P)^A ≤ ∑ n∈Ico P (2*P),((rows n).card:ℝ) →
      ∀ ε : ℝ, 0≤ε → ε≤1/((P:ℝ)^(1/(d:ℝ)))^2 → ∀ f g : ℕ→ℂ, (∀ n, ‖f n‖=1) → (∀ n, ‖g n‖=1) →
      (∀ n∈Ico P (2*P), ∀ t∈rows n, ‖(f n)^t-(g t)^n‖≤ε) →
      ∃ Q : ℕ, 0<Q ∧ (Q:ℝ)≤(Real.log P)^B ∧ ∃ v : ℂ, ‖v‖=1 ∧ ∃ S ⊆ Ico P (2*P), ∃ T ⊆ Ico P (2*P),
        (P:ℝ)^2/(Real.log P)^B ≤ ∑ t∈T,((S.filter (fun n => t∈rows n)).card:ℝ) ∧
        (∀ n∈S, ‖(f n)^Q-v^n‖≤(Real.log P)^B*ε/P) ∧ ∀ t∈T, ‖(g t)^Q-v^t‖≤(Real.log P)^B*ε/P := by
  let a := A+1
  let e := a*2+(a*2+1)*(d+1)+1
  have he1 : 1≤e := by dsimp [e]; omega
  have haE : a*2+1≤e := by dsimp [e]; omega
  have hdreal : 1≤(d:ℝ) := by exact_mod_cast hd
  have hdp : 0<(d:ℝ) := by exact_mod_cast hd
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  refine ⟨e*8,?_⟩
  filter_upwards [hn.eventually (ThinBoundary.eventual_log_power (e*8) (1/(d:ℝ)) 7000 (by positivity)),
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 80000,Filter.eventually_ge_atTop (2:ℕ)] with P hpower hl hP
  intro rows hrows hmass ε hε hεp f g hf hg hrel
  let l := Real.log (P:ℝ)
  let S := l^a
  let Z := l^e
  let D := (P:ℝ)^(1/(d:ℝ))
  let M := ⌈D⌉₊
  let H₀ := ⌈48*S^2⌉₊
  let δ := 1/S
  let η := 1/Z
  change 80000≤l at hl
  have hl1 : 1≤l := by linarith
  have hlp : 0<l := by linarith
  have hlZ : l≤Z := by simpa only [pow_one] using pow_le_pow_right₀ hl1 he1
  have hz1 : 1≤Z := hl1.trans hlZ
  have hz : 0<Z := by linarith
  have hs1 : 1≤S := one_le_pow₀ hl1
  have hs : 0<S := by linarith
  have hP1 : 1≤(P:ℝ) := by exact_mod_cast (show 1≤P by omega)
  have hp : 0<(P:ℝ) := by linarith
  have hD1 : 1≤D := Real.one_le_rpow hP1 (by positivity)
  have hD : 0<D := by linarith
  have hδ : 0<δ := one_div_pos.mpr hs
  have hδ1 : δ≤1 := (div_le_one hs).mpr hs1
  have hη : 0<η := one_div_pos.mpr hz
  have hη1 : η≤1 := (div_le_one hz).mpr hz1
  have hB : l^(e*8)=Z^8 := pow_mul ..
  change 7000*l^(e*8)≤D at hpower
  rw [hB] at hpower
  have hZle : Z≤D := calc
    _ ≤ Z^8 := by simpa only [pow_one] using pow_le_pow_right₀ hz1 (by norm_num : 1≤8)
    _ ≤ 7000*Z^8 := le_mul_of_one_le_left (by positivity) (by norm_num)
    _ ≤ _ := hpower
  have hHpos : 0<H₀ := Nat.ceil_pos.mpr (by positivity)
  have hSscale : S^2*l≤Z := calc
    _ = l^(a*2+1) := by dsimp only [S]; rw [pow_succ l (a*2),pow_mul l a 2]
    _ ≤ _ := pow_le_pow_right₀ hl1 haE
  have hS2 : S^2≤Z := (le_mul_of_one_le_right (sq_nonneg S) hl1).trans hSscale
  have hH : (H₀:ℝ)≤Z := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0≤48*S^2)
    change (H₀:ℝ)<_ at hh
    have hs2 : 1≤S^2 := one_le_pow₀ hs1
    calc _ ≤ 49*S^2 := by linarith
         _ ≤ S^2*l := by linarith only [mul_le_mul_of_nonneg_right (show 49≤l by linarith) (sq_nonneg S)]
         _ ≤ _ := hSscale
  have hMlo : D≤(M:ℝ) := Nat.le_ceil D
  have hMhi : (M:ℝ)≤2*D := by have hh := Nat.ceil_lt_add_one hD.le; change (M:ℝ)<_ at hh; linarith
  have hMP : M≤P := Nat.ceil_le.mpr (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP1 ((div_le_one hdp).mpr hdreal))
  have hreach : P≤M^d := by
    have hdist : D^d=(P:ℝ) := by
      dsimp only [D]; rw [←Real.rpow_natCast,←Real.rpow_mul hp.le,one_div_mul_cancel hdp.ne',Real.rpow_one]
    have hh := pow_le_pow_left₀ hD.le hMlo d
    rw [hdist] at hh; exact_mod_cast hh
  have hscale : 48 ≤ δ^2*(H₀:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (Nat.le_ceil (48*S^2)) (sq_nonneg δ)
    change δ^2*(48*S^2)≤δ^2*(H₀:ℝ) at hh
    exact (by dsimp only [δ]; field_simp : (48:ℝ)=δ^2*(48*S^2)).le.trans hh
  have hZeq : Z = S^2*(S^2*l)^(d+1)*l := by simp only [Z,e,S,pow_add,pow_mul,pow_one]
  have hdens : 4*η≤δ*((δ^2/8)^(d+1)*δ) := by
    have hlow : 1/(S^2*l)≤δ^2/8 := calc
      _ ≤ 1/(S^2*8) := one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg S))
      _ = _ := by dsimp only [δ]; ring
    calc
      _ ≤ l*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = δ*((1/(S^2*l))^(d+1)*δ) := by dsimp only [η,δ]; rw [hZeq,one_div_pow]; field_simp
      _ ≤ _ := by gcongr
  have hrecip : 1/δ^2=S^2 := by simp only [δ,one_div,inv_pow,inv_inv]
  have hsize : (recurrenceSize η:ℝ) ≤ Z^5 := recurrence_size_upper (by linarith)
  have hbud : (recurrenceSize η:ℝ)*(194*H₀*M*ε/δ^2) ≤ 1/18 := by
    calc
      _ = ((recurrenceSize η:ℝ)*H₀*(1/δ^2))*(194*M*ε) := by ring
      _ ≤ (Z^5*Z*Z)*(194*(2*D)*(1/D^2)) := by rw [hrecip]; gcongr
      _ = 388*Z^7/D := by field_simp; ring
      _ ≤ _ := by
        apply (div_le_iff₀ hD).mpr
        have hh := pow_le_pow_right₀ hz1 (by norm_num : 7≤8)
        linarith only [hpower,hh,pow_nonneg hz.le 7]
  have hdense : 2*δ*(P:ℝ)^2 ≤ ∑ n∈Ico P (2*P),((rows n).card:ℝ) := by
    apply le_trans _ hmass
    calc _ ≤ (l*δ)*(P:ℝ)^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hδ.le) (sq_nonneg _)
         _ = _ := by change l*(1/l^(A+1))*(P:ℝ)^2=(P:ℝ)^2/l^A; rw [pow_succ]; field_simp
  obtain ⟨Q,hQ,hQcap,v,hv,E,hE,T,hT,hcount,frow,gcol⟩ := monomial_alignment (by omega : 0<P) hHpos
    (by exact_mod_cast hH.trans (hZle.trans hMlo)) hMP hreach rows hrows hδ hδ1 hη hη1 hε hdense hscale hdens hbud f g hf hg hrel
  let count := ∑ t∈T,((E.filter (fun n => t∈rows n)).card:ℝ)
  have hc : 0≤count := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hQ6 : (Q:ℝ)≤Z^6 := (Nat.cast_le.mpr hQcap).trans (by
    rw [Nat.cast_mul]; exact (mul_le_mul hH hsize (Nat.cast_nonneg _) hz.le).trans_eq (by ring))
  have h68 := pow_le_pow_right₀ hz1 (by norm_num : 6≤8)
  have hcount' : (P:ℝ)^2/Z^8 ≤ count := by
    have hn : 4/Z≤δ^2*(δ^2/8)^(d+1) := calc
      _ = 4*η := by dsimp only [η]; ring
      _ ≤ _ := hdens
      _ = _ := by ring
    have he := ((mul_le_mul_of_nonneg_right hn (sq_nonneg (P:ℝ))).trans hcount).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize (by norm_num : (0:ℝ)≤2)) hc)
    have hz6 : (P:ℝ)^2 ≤ Z^6*count := by
      have hh := mul_le_mul_of_nonneg_left he hz.le
      change Z*(4/Z*P^2)≤Z*(2*Z^5*count) at hh
      have heq : Z*(4/Z*P^2)=4*(P:ℝ)^2 := by field_simp
      rw [heq] at hh
      linarith only [hh,sq_nonneg (P:ℝ)]
    apply (div_le_iff₀ (pow_pos hz _)).mpr
    exact hz6.trans ((mul_le_mul_of_nonneg_right h68 hc).trans_eq (by ring))
  have htol : 770*Q*ε/(δ^2*P) ≤ Z^8*ε/P := calc
    _ = (770*(Q:ℝ)*(1/δ^2))*ε/P := by ring
    _ ≤ (Z*Z^6*Z)*ε/P := by rw [hrecip]; gcongr; linarith
    _ = _ := by ring
  change ∃ Q : ℕ, 0<Q ∧ (Q:ℝ)≤l^(e*8) ∧ _
  refine ⟨Q,hQ,hQ6.trans (h68.trans_eq hB.symm),v,hv,E,hE,T,hT,?_,?_,?_⟩
  · simpa only [←hB] using hcount'
  · intro n hn; exact (frow n hn).trans (htol.trans_eq (by rw [←hB]))
  · intro t ht; exact (gcol t ht).trans (htol.trans_eq (by rw [←hB]))

private theorem incidence_rows {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (S : Finset ι) (T : Finset κ)
    (r : ι→κ→Prop) [DecidableRel r] : ((S ×ˢ T).filter (fun p => r p.1 p.2)).card = ∑ i∈S,(T.filter (r i)).card := by
  simp only [card_eq_sum_ones,sum_filter,sum_product]

private theorem incidence_columns {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (S : Finset ι) (T : Finset κ)
    (r : ι→κ→Prop) [DecidableRel r] : ((S ×ˢ T).filter (fun p => r p.1 p.2)).card = ∑ j∈T,(S.filter (fun i => r i j)).card := by
  simp only [card_eq_sum_ones,sum_filter,sum_product_right]

private theorem choose_phase_lists {P : ℕ} (E : Finset (ℕ×ℕ)) (hE : E ⊆ Ico P (2*P) ×ˢ Ico P (2*P))
    (F G : ℕ→Finset ℂ) {K ε : ℝ} (hK : 0≤K) (hF : ∀ n∈Ico P (2*P), ((F n).card:ℝ)≤K)
    (hG : ∀ n∈Ico P (2*P), ((G n).card:ℝ)≤K) (hFu : ∀ n, ∀ w∈F n, ‖w‖=1) (hGu : ∀ n, ∀ w∈G n, ‖w‖=1)
    (hedge : ∀ p∈E, ∃ u∈F p.1, ∃ v∈G p.2, ‖u^p.2-v^p.1‖≤ε) :
    ∃ f g : ℕ→ℂ, (∀ n, ‖f n‖=1) ∧ (∀ n, ‖g n‖=1) ∧ ∃ D ⊆ E, (E.card:ℝ)≤K^2*D.card ∧
      ∀ p∈D, f p.1∈F p.1 ∧ g p.2∈G p.2 ∧ ‖(f p.1)^p.2-(g p.2)^p.1‖≤ε := by
  let valid := fun (p : ℕ×ℕ) (u : ℂ) => ∃ v∈G p.2, ‖u^p.2-v^p.1‖≤ε
  have hc (n : ℕ) (hn : n∈E.image Prod.fst) : ((F n).card:ℝ)≤K := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact hF _ (mem_product.mp (hE hp)).1
  obtain ⟨f₀,hf₀,h₁⟩ := shared_centers E Prod.fst F valid hc hedge
  let B := E.filter (fun p => valid p (f₀ p.1))
  let valid' := fun (p : ℕ×ℕ) (v : ℂ) => ‖(f₀ p.1)^p.2-v^p.1‖≤ε
  have hc' (n : ℕ) (hn : n∈B.image Prod.snd) : ((G n).card:ℝ)≤K := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact hG _ (mem_product.mp (hE (mem_filter.mp hp).1)).2
  obtain ⟨g₀,hg₀,h₂⟩ := shared_centers B Prod.snd G valid' hc' (fun p hp => (mem_filter.mp hp).2)
  let D := B.filter (fun p => valid' p (g₀ p.2))
  let f := fun n => if n∈E.image Prod.fst then f₀ n else 1
  let g := fun n => if n∈B.image Prod.snd then g₀ n else 1
  have hf (n : ℕ) : ‖f n‖=1 := by
    by_cases h : n∈E.image Prod.fst
    · simpa only [f,ite_eq_left h] using hFu n _ (hf₀ n h)
    · simp only [f,ite_eq_right h,norm_one]
  have hg (n : ℕ) : ‖g n‖=1 := by
    by_cases h : n∈B.image Prod.snd
    · simpa only [g,ite_eq_left h] using hGu n _ (hg₀ n h)
    · simp only [g,ite_eq_right h,norm_one]
  refine ⟨f,g,hf,hg,D,(filter_subset ..).trans (filter_subset ..),?_,?_⟩
  · have h1 : (E.card:ℝ)≤K*B.card := by
      apply h₁.trans_eq
      apply congrArg (fun s : Finset (ℕ×ℕ) => K*(s.card:ℝ))
      ext p; simp only [B,mem_filter]
    have h2 : (B.card:ℝ)≤K*D.card := by
      apply h₂.trans_eq
      apply congrArg (fun s : Finset (ℕ×ℕ) => K*(s.card:ℝ))
      ext p; simp only [D,mem_filter]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hK).trans_eq (by ring))
  · intro p hp
    obtain ⟨hB,hv⟩ := mem_filter.mp hp
    have hE' := (mem_filter.mp hB).1
    have hF' := mem_image_of_mem Prod.fst hE'
    have hG' := mem_image_of_mem Prod.snd hB
    simpa only [f,g,ite_eq_left hF',ite_eq_left hG'] using And.intro (hf₀ _ hF') (And.intro (hg₀ _ hG') hv)

/-- Each dilation may have a short list of possible phases before alignment. -/
theorem phase_list_alignment (A J d : ℕ) (hd : 0 < d) :
    ∃ B : ℕ, ∀ᶠ P : ℕ in Filter.atTop, ∀ E : Finset (ℕ×ℕ), E ⊆ Ico P (2*P) ×ˢ Ico P (2*P) →
      (P:ℝ)^2/(Real.log P)^A ≤ E.card → ∀ F G : ℕ→Finset ℂ,
      (∀ n∈Ico P (2*P), ((F n).card:ℝ)≤(Real.log P)^J) → (∀ n∈Ico P (2*P), ((G n).card:ℝ)≤(Real.log P)^J) →
      (∀ n, ∀ w∈F n, ‖w‖=1) → (∀ n, ∀ w∈G n, ‖w‖=1) → ∀ ε : ℝ, 0≤ε → ε≤1/((P:ℝ)^(1/(d:ℝ)))^2 →
      (∀ p∈E, ∃ u∈F p.1, ∃ v∈G p.2, ‖u^p.2-v^p.1‖≤ε) →
      ∃ Q : ℕ, 0<Q ∧ (Q:ℝ)≤(Real.log P)^B ∧ ∃ v : ℂ, ‖v‖=1 ∧ ∃ D ⊆ E, (P:ℝ)^2/(Real.log P)^B ≤ D.card ∧
      ∃ f g : ℕ→ℂ, ∀ p∈D, f p.1∈F p.1 ∧ g p.2∈G p.2 ∧ ‖(f p.1)^p.2-(g p.2)^p.1‖≤ε ∧
        ‖(f p.1)^Q-v^p.1‖≤(Real.log P)^B*ε/P ∧ ‖(g p.2)^Q-v^p.2‖≤(Real.log P)^B*ε/P := by
  obtain ⟨B,h⟩ := polylog_monomial_alignment (A+J*2) d hd
  refine ⟨B,?_⟩
  filter_upwards [h,Filter.eventually_ge_atTop (2:ℕ)] with P hal hP
  intro E hsub hmass F G hF hG hFu hGu ε hε heps hE
  let l := Real.log (P:ℝ)
  have hl : 0<l := Real.log_pos (by exact_mod_cast (show 1<P by omega))
  obtain ⟨f,g,hf,hg,C,hC,hcap,hphase⟩ := choose_phase_lists E hsub F G (pow_nonneg hl.le J) hF hG hFu hGu hE
  let I := Ico P (2*P)
  let row := fun n => I.filter (fun t => (n,t)∈C)
  have hCsub := hC.trans hsub
  have he : (I ×ˢ I).filter (fun p => p∈C)=C := by
    ext p; simp only [mem_filter,and_iff_right_iff_imp]; exact fun hp => hCsub hp
  have hc : C.card=∑ n∈I,(row n).card := by
    have hh := incidence_rows I I (fun n t => (n,t)∈C)
    simpa only [Prod.mk.eta,he] using hh
  have hbig : (P:ℝ)^2/l^(A+J*2) ≤ C.card := calc
    _ = ((P:ℝ)^2/l^A)/(l^J)^2 := by rw [pow_add,pow_mul]; ring
    _ ≤ (E.card:ℝ)/(l^J)^2 := div_le_div_of_nonneg_right hmass (sq_nonneg _)
    _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos (pow_pos hl _))).mpr (by linarith only [hcap])
  have hdense : (P:ℝ)^2/(Real.log P)^(A+J*2) ≤ ∑ n∈I,((row n).card:ℝ) := by
    have hh : (C.card:ℝ)=∑ n∈I,((row n).card:ℝ) := by exact_mod_cast hc
    exact hbig.trans_eq hh
  obtain ⟨Q,hQ,hQb,v,hv,S,hS,T,hT,hsize,houtF,houtG⟩ := hal row (fun _ _ => filter_subset ..) hdense ε hε heps f g hf hg
    (fun n _ t ht => (hphase (n,t) (mem_filter.mp ht).2).2.2)
  let D := (S ×ˢ T).filter (fun p => p∈C)
  have hcard : D.card = ∑ t∈T,(S.filter (fun n => t∈row n)).card := by
    have heq (t : ℕ) (ht : t∈T) : S.filter (fun n => (n,t)∈C)=S.filter (fun n => t∈row n) := by
      exact filter_congr (fun n _ => ⟨fun h => mem_filter.mpr ⟨hT ht,h⟩,fun h => (mem_filter.mp h).2⟩)
    calc _ = ∑ t∈T,(S.filter (fun n => (n,t)∈C)).card := incidence_columns S T (fun n t => (n,t)∈C)
         _ = _ := sum_congr rfl (fun t ht => congrArg card (heq t ht))
  refine ⟨Q,hQ,hQb,v,hv,D,(fun p hp => hC (mem_filter.mp hp).2),?_,f,g,?_⟩
  · rw [hcard,Nat.cast_sum]; exact hsize
  · intro p hp
    obtain ⟨hprod,hmem⟩ := mem_filter.mp hp
    obtain ⟨hf',hg',hpair⟩ := hphase p hmem
    exact ⟨hf',hg',hpair,houtF p.1 (mem_product.mp hprod).1,houtG p.2 (mem_product.mp hprod).2⟩

/-- A dense family of powers close to one common value in a translated interval forces near-periodicity. -/
theorem translated_recurrence {y L : ℕ} (hL : 0 < L) (S : Finset ℕ) (hS : S ⊆ Ico y (y+L))
    {δ ε : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) (hε : 0≤ε) (hsize : 4≤δ*(L:ℝ)) (hdense : δ*(L:ℝ) ≤ S.card)
    (hsmall : (recurrenceSize (δ/2):ℝ)*(2*ε)≤1/2) {v u : ℂ} (hv : ‖v‖=1) (hret : ∀ n∈S, ‖v^n-u‖≤ε) :
    ∃ q : ℕ, 0<q ∧ q < recurrenceSize (δ/2) ∧ ‖v^q-1‖ ≤ 16*q*ε/(δ*L) := by
  have hlp : 0<(L:ℝ) := by exact_mod_cast hL
  have hne : S.Nonempty := card_pos.mp (by exact_mod_cast (mul_pos hδ hlp).trans_le hdense)
  let s := S.min' hne
  let I := S.image (fun n => n-s)
  let k := ⌈δ*(L:ℝ)/4⌉₊
  let B := I.filter (fun j => k≤j)
  have hs : s∈S := S.min'_mem hne
  have hmin (n : ℕ) (hn : n∈S) : s≤n := S.min'_le n hn
  have hI : I.card=S.card := card_image_of_injOn (by
    intro n hn m hm he
    change n-s=m-s at he
    have h₁ := hmin n hn
    have h₂ := hmin m hm
    omega)
  have hIL : I ⊆ range L := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (by have := (mem_Ico.mp (hS hs)).1; have := (mem_Ico.mp (hS hn)).2; omega)
  have hsub : I ⊆ B ∪ range k := by
    intro j hj
    by_cases h : k≤j
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,h⟩)
    · exact mem_union_right _ (mem_range.mpr (lt_of_not_ge h))
  have hc : I.card≤B.card+k := ((card_le_card hsub).trans (card_union_le ..)).trans_eq (by rw [card_range])
  have hlo : δ*(L:ℝ)/4 ≤ (k:ℝ) := Nat.le_ceil _
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hdB : (δ/2)*(L:ℝ) ≤ B.card := by
    have hcast : (S.card:ℝ)≤B.card+(k:ℝ) := by rw [←hI]; exact_mod_cast hc
    have hhi := Nat.ceil_lt_add_one (by positivity : 0≤δ*(L:ℝ)/4)
    change (k:ℝ)<_ at hhi
    linarith only [hsize,hdense,hcast,hhi]
  have hB (j : ℕ) (hj : j∈B) : j∈Ico k L := mem_Ico.mpr ⟨(mem_filter.mp hj).2,mem_range.mp (hIL (mem_filter.mp hj).1)⟩
  have hm : 4896*(1/((δ/2)/2))^4 < (recurrenceSize (δ/2):ℝ) := by
    simp only [recurrenceSize,Nat.cast_add,Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hclose (j : ℕ) (hj : j∈B) : ‖v^j-1‖≤2*ε := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp (mem_filter.mp hj).1
    have he : v^n-v^s=v^s*(v^(n-s)-1) := by rw [mul_sub,mul_one,←pow_add,show s+(n-s)=n by have := hmin n hn; omega]
    have hh := norm_sub_le_norm_sub_add_norm_sub (v^n) u (v^s)
    rw [he,norm_mul,norm_pow,hv,one_pow,one_mul,norm_sub_rev u (v^s)] at hh
    linarith only [hh,hret n hn,hret s hs]
  obtain ⟨q,hq,hqm,hqv⟩ := rotation_recurrence hk hL B hB (by linarith : 0<δ/2) (by linarith : δ/2≤1)
    hdB hm hsmall hv hclose
  refine ⟨q,hq,hqm,hqv.trans ?_⟩
  apply (div_le_div_iff₀ (by exact_mod_cast hk : 0<(k:ℝ)) (mul_pos hδ hlp)).mpr
  linarith only [mul_le_mul_of_nonneg_right hlo (mul_nonneg (Nat.cast_nonneg q) hε)]

private theorem angular_chord (x y : ℝ) :
    ‖Complex.exp (Complex.I*(x:ℂ))-Complex.exp (Complex.I*(y:ℂ))‖ ≤ |x-y| := by
  have he : Complex.exp (Complex.I*(x:ℂ))-Complex.exp (Complex.I*(y:ℂ)) =
      (Complex.exp (Complex.I*((x-y:ℝ):ℂ))-1)*Complex.exp (Complex.I*(y:ℂ)) := by
    rw [sub_mul,←Complex.exp_add,one_mul]
    congr 2
    push_cast; ring
  have hu : ‖Complex.exp (Complex.I*(y:ℂ))‖=1 := by rw [mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I]
  rw [he,norm_mul,hu,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- A dense upper cell produces an inverse-coordinate phase shared by all its lower incidences. -/
theorem inverse_coordinate_profile {y L : ℕ} (hL : 0 < L) (S : Finset ℕ) (hS : S ⊆ Ico y (y+L))
    {δ ε : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) (hε : 0≤ε) (hsize : 4≤δ*(L:ℝ)) (hdense : δ*(L:ℝ) ≤ S.card)
    (hsmall : (recurrenceSize (δ/2):ℝ)*(2*ε)≤1/2) {v u : ℂ} (hv : ‖v‖=1) (hret : ∀ n∈S, ‖v^n-u‖≤ε)
    (Z : ℝ) (hZ : 0≤Z) :
    ∃ q : ℕ, 0<q ∧ q < recurrenceSize (δ/2) ∧ ∃ T : ℝ, |T| ≤ Z*(32*q*ε/(δ*L)) ∧
      ∀ (x : ℝ) (m : ℕ) (w : ℂ), ‖w‖=1 → ‖v^m-w‖≤ε →
        ‖w^q-Complex.exp (Complex.I*((T/x:ℝ):ℂ))‖ ≤ q*ε+|(m:ℝ)-Z/x| * (32*q*ε/(δ*L)) := by
  obtain ⟨q,hq,hql,hh⟩ := translated_recurrence hL S hS hδ hδ1 hε hsize hdense hsmall hv hret
  let θ := (v^q).arg
  have hunit : ‖v^q‖=1 := by rw [norm_pow,hv,one_pow]
  have hang : |θ|≤32*q*ε/(δ*L) := (unit_argument_bound (v^q) hunit).trans
    ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))
  refine ⟨q,hq,hql,Z*θ,by rw [abs_mul,abs_of_nonneg hZ]; exact mul_le_mul_of_nonneg_left hang hZ,?_⟩
  intro x m w hw hnear
  have he : Complex.exp (Complex.I*(θ:ℂ))=v^q := unit_exp_arg (v^q) hunit
  have hp : (v^m)^q=Complex.exp (Complex.I*(((m:ℝ)*θ:ℝ):ℂ)) := by
    rw [←pow_mul,Nat.mul_comm m q,pow_mul,←he,←Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hn := (unit_power (by rw [norm_pow,hv,one_pow] : ‖v^m‖=1) hw q).trans
    (mul_le_mul_of_nonneg_left hnear (Nat.cast_nonneg q))
  rw [norm_sub_rev] at hn
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((v^m)^q) _).trans (add_le_add hn _)
  rw [hp]
  calc
    _ ≤ |(m:ℝ)*θ-Z*θ/x| := angular_chord ..
    _ = |(m:ℝ)-Z/x| * |θ| := by rw [←abs_mul]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hang (abs_nonneg _)

/-- Starts are separated on the natural window scale. -/
def Separated (H : ℕ) (E : Finset ℕ) : Prop := ∀ x∈E, ∀ u∈E, x < u → x+H ≤ u

private def cellStarts (E : Finset ℕ) (M H Z a : ℕ) :=
  E.filter (fun x => Z ≤ a*x+4*(M*H) ∧ a*x ≤ Z+5*(M*H))

private theorem separated_diameter {H k : ℕ} (hH : 0 < H) {S : Finset ℕ} (hs : Separated H S)
    (hdiam : ∀ s∈S, ∀ x∈S, x ≤ s+k*H) : S.card ≤ k+1 := by
  by_cases hne : S.Nonempty
  · let s := S.min' hne
    have hmin : s∈S := S.min'_mem hne
    let cell := fun x : ℕ => x/H
    have hinj : Set.InjOn cell (↑S : Set ℕ) := by
      intro x hx u hu he
      have hb := same_cell_distance hH he
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · rw [Nat.dist_eq_sub_of_le h.le] at hb; have := hs x hx u hu h; omega
      · rw [Nat.dist_eq_sub_of_le_right h.le] at hb; have := hs u hu x hx h; omega
    have hsub : S.image cell ⊆ Icc (s/H) (s/H+k) := by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      have h := Nat.div_le_div_right (hdiam s hmin x hx) (c:=H)
      rw [Nat.add_mul_div_right _ _ hH] at h
      exact mem_Icc.mpr ⟨Nat.div_le_div_right (S.min'_le x hx),h⟩
    have h := card_le_card hsub
    rw [card_image_of_injOn hinj,Nat.card_Icc] at h; omega
  · simp [not_nonempty_iff_eq_empty.mp hne]

private theorem cell_count {E : Finset ℕ} {H M a Z : ℕ} (hH : 0 < H) (hM : 0 < M) (ha : M ≤ a)
    (hsep : Separated H E) : (cellStarts E M H Z a).card ≤10 := by
  let S := cellStarts E M H Z a
  have hs : Separated H S := fun x hx u hu => hsep x (mem_filter.mp hx).1 u (mem_filter.mp hu).1
  apply separated_diameter (k:=9) hH hs
  intro s hsm x hxm
  have hl := (mem_filter.mp hsm).2.1
  have hu := (mem_filter.mp hxm).2.2
  apply Nat.le_of_mul_le_mul_left _ (hM.trans_le ha)
  calc
    a*x ≤ Z+5*(M*H) := hu
    _ ≤ (a*s+4*(M*H))+5*(M*H) := Nat.add_le_add_right hl _
    _ = a*s+9*(M*H) := by ring
    _ ≤ a*s+9*(a*H) := Nat.add_le_add_left (Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right H ha)) _
    _ = _ := by ring

private theorem projected_cell_count {M H Z : ℕ} {E : Finset ℕ} (hM : 0 < M) (hH : 0 < H) (hsep : Separated H E)
    (R : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
    (hrows : ∀ p∈R, p.1.2∈Ico M (2*M) ∧ p.2.2∈Ico M (2*M) ∧ p.1.1∈cellStarts E M H Z p.1.2 ∧ p.2.1∈cellStarts E M H Z p.2.2) :
    R.card ≤ 100*(R.image (fun p => (p.1.2,p.2.2))).card := by
  let proj := fun p : (ℕ×ℕ)×(ℕ×ℕ) => (p.1.2,p.2.2)
  let D := R.image proj
  let fiber := fun s => R.filter (fun p => proj p=s)
  have hc (s : ℕ×ℕ) (hs : s∈D) : (fiber s).card ≤100 := by
    obtain ⟨p,hp,he⟩ := mem_image.mp hs
    have h₁ := (hrows p hp).1
    have h₂ := (hrows p hp).2.1
    have hM₁ : M ≤ s.1 := by rw [←he]; exact (mem_Ico.mp h₁).1
    have hM₂ : M ≤ s.2 := by rw [←he]; exact (mem_Ico.mp h₂).1
    let pos := fun p : (ℕ×ℕ)×(ℕ×ℕ) => (p.1.1,p.2.1)
    have hinj : Set.InjOn pos (↑(fiber s) : Set _) := by
      intro p hp u hu heq
      have h := (mem_filter.mp hp).2.trans (mem_filter.mp hu).2.symm
      change (p.1.1,p.2.1)=(u.1.1,u.2.1) at heq
      change (p.1.2,p.2.2)=(u.1.2,u.2.2) at h
      obtain ⟨hx,hy⟩ := Prod.mk.inj heq
      obtain ⟨ha,hb⟩ := Prod.mk.inj h
      exact Prod.ext (Prod.ext hx ha) (Prod.ext hy hb)
    have hmap : (fiber s).image pos ⊆ cellStarts E M H Z s.1 ×ˢ cellStarts E M H Z s.2 := by
      intro i hi
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      obtain ⟨hR,heq⟩ := mem_filter.mp hu
      rw [←heq]
      exact mem_product.mpr (hrows u hR).2.2
    have h := card_le_card hmap
    rw [card_image_of_injOn hinj,card_product] at h
    exact h.trans (Nat.mul_le_mul (cell_count hH hM hM₁ hsep) (cell_count hH hM hM₂ hsep))
  rw [card_eq_sum_card_image proj R]
  exact (sum_le_sum hc).trans_eq (by simp [D,proj,Nat.mul_comm])

/-- A populated upper grid cell supplies one phase and many incidences at the larger scale. -/
theorem scale_up_cell (A d : ℕ) (hd : 0 < d) :
    ∃ B : ℕ, ∀ᶠ M : ℕ in Filter.atTop, ∀ H Z : ℕ, 0 < H → ∀ E : Finset ℕ, Separated H E →
      ∀ z : ℕ→ℂ, (∀ x∈E, ‖z x‖=1) → ∀ ε : ℝ, 0 ≤ε → ε ≤1/((M:ℝ)^(1/(d:ℝ)))^2 →
      ∀ R : Finset ((ℕ×ℕ)×(ℕ×ℕ)), (M:ℝ)^2/(Real.log M)^A ≤ R.card →
      (∀ p∈R, p.1.2∈Ico M (2*M) ∧ p.2.2∈Ico M (2*M) ∧ p.1.1∈cellStarts E M H Z p.1.2 ∧
        p.2.1∈cellStarts E M H Z p.2.2 ∧ ‖(z p.1.1)^p.2.2-(z p.2.1)^p.1.2‖≤ε) →
      ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤(Real.log M)^B ∧ ∃ v : ℂ, ‖v‖=1 ∧ ∃ D ⊆ Ico M (2*M),
        (M:ℝ)/(Real.log M)^B ≤ D.card ∧ ∀ a∈D, ∃ x∈cellStarts E M H Z a, ‖(z x)^Q-v^a‖≤(Real.log M)^B*ε/M := by
  obtain ⟨B,h⟩ := phase_list_alignment (A+1) 1 d hd
  have hlm := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨B,?_⟩
  filter_upwards [h,hlm.eventually_ge_atTop 100,Filter.eventually_ge_atTop (1:ℕ)] with M hbig hlog hM
  intro H Z hH E hs z hz ε hε heps R hsize hpair
  let I := Ico M (2*M)
  let l := Real.log (M:ℝ)
  change 100 ≤ l at hlog
  have hl : 0 < l := by linarith
  have hm : 0 <(M:ℝ) := by exact_mod_cast hM
  let proj := fun p : (ℕ×ℕ)×(ℕ×ℕ) => (p.1.2,p.2.2)
  let F := fun a => (cellStarts E M H Z a).image z
  let C := R.image proj
  have hC : C ⊆ I ×ˢ I := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨(hpair r hr).1,(hpair r hr).2.1⟩
  have hcap : R.card ≤ 100*C.card := projected_cell_count hM hH hs R (by
    intro p hp; obtain ⟨ha,hb,hx,hy,_⟩ := hpair p hp; exact ⟨ha,hb,hx,hy⟩)
  have hdense : (M:ℝ)^2/l^(A+1) ≤ C.card := by
    apply (div_le_iff₀ (pow_pos hl _)).mpr
    have hbound := (div_le_iff₀ (pow_pos hl _)).mp hsize
    have hh := mul_le_mul (by exact_mod_cast hcap : (R.card:ℝ) ≤100*C.card) (le_refl (l^A)) (pow_nonneg hl.le _) (by positivity)
    have hfactor := mul_le_mul_of_nonneg_right hlog (mul_nonneg (Nat.cast_nonneg C.card) (pow_nonneg hl.le A))
    rw [pow_succ l A]; linarith only [hbound,hh,hfactor]
  have hcount (a : ℕ) (ha : a∈I) : ((F a).card:ℝ) ≤(Real.log M)^1 := by
    have h₁ : (F a).card ≤ 10 := card_image_le.trans (cell_count hH hM (mem_Ico.mp ha).1 hs)
    rw [pow_one]
    exact (Nat.cast_le.mpr h₁).trans (by change (10:ℝ) ≤ l; linarith)
  have hunit (a : ℕ) (v : ℂ) (hv : v∈F a) : ‖v‖=1 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact hz x (mem_filter.mp hx).1
  obtain ⟨Q,hQ,hQb,v,hv,T,hT,hTsize,f,g,hph⟩ := hbig C hC hdense F F hcount hcount hunit hunit ε hε heps (by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    obtain ⟨_,_,hx,hy,hphase⟩ := hpair r hr
    exact ⟨z r.1.1,mem_image_of_mem z hx,z r.2.1,mem_image_of_mem z hy,hphase⟩)
  let D := T.image Prod.fst
  have hsub : D ⊆ I := by intro a ha; obtain ⟨p,hp,rfl⟩ := mem_image.mp ha; exact (mem_product.mp (hC (hT hp))).1
  have hbox : T ⊆ D ×ˢ I := fun p hp => mem_product.mpr ⟨mem_image_of_mem Prod.fst hp,(mem_product.mp (hC (hT hp))).2⟩
  have hnum : T.card ≤ D.card*M := by have h := card_le_card hbox; rw [card_product,show I.card=M by dsimp only [I]; rw [Nat.card_Ico]; omega] at h; exact h
  refine ⟨Q,hQ,hQb,v,hv,D,hsub,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hm
    have hh := hTsize.trans (by exact_mod_cast hnum : (T.card:ℝ) ≤ D.card*M)
    calc _ = (M:ℝ)^2/l^B := by ring
         _ ≤ _ := hh
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨hf,_,_,hal,_⟩ := hph p hp
    obtain ⟨x,hx,he⟩ := mem_image.mp hf
    exact ⟨x,hx,he ▸ hal⟩

private theorem large_fibers {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (S : Finset ι) (g : ι→κ)
    (Y : Finset κ) (hY : ∀ i∈S, g i∈Y) {t u : ℝ} (ht : 0 ≤ t)
    (hu : ∀ k∈Y, ((S.filter (fun i => g i=k)).card:ℝ) ≤ u) :
    let rich := Y.filter (fun k => t ≤((S.filter (fun i => g i=k)).card:ℝ))
    (S.card:ℝ) ≤ (Y.card:ℝ)*t+(rich.card:ℝ)*u := by
  let f := fun k => ((S.filter (fun i => g i=k)).card:ℝ)
  let rich := Y.filter (fun k => t ≤ f k)
  have hc : (S.card:ℝ) = ∑ k∈Y,f k := by dsimp only [f]; exact_mod_cast card_eq_sum_card_fiberwise hY
  have h₁ : (∑ k∈rich, f k) ≤ (rich.card:ℝ)*u := calc
    _ ≤ ∑ _k∈rich,u := sum_le_sum (fun k hk => hu k (mem_filter.mp hk).1)
    _ = _ := by rw [sum_const,nsmul_eq_mul]
  have h₂ : (∑ k∈Y \ rich, f k) ≤ (Y.card:ℝ)*t := calc
    _ ≤ ∑ _k∈Y \ rich,t := sum_le_sum (fun k hk => (lt_of_not_ge (fun h =>
      (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨(mem_sdiff.mp hk).1,h⟩))).le)
    _ = ((Y \ rich).card:ℝ)*t := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) ht
  rw [hc,←sum_sdiff (f:=f) (show rich⊆Y from filter_subset ..)]
  exact add_le_add h₂ h₁

private def crossEdge (p : (ℕ×ℕ)×(ℕ×ℕ)) : (ℕ×ℕ)×(ℕ×ℕ) := ((p.1.1,p.2.2),(p.2.1,p.1.2))

private theorem upper_products {M H a c x u y : ℕ} (ha : a <2*M) (hc : c <2*M)
    (hx : x ≤ a*y+H) (hu : c*y ≤ u+H) : c*x ≤ a*u+4*(M*H) := by
  calc
    _ ≤ c*(a*y+H) := Nat.mul_le_mul_left _ hx
    _ = a*(c*y)+c*H := by ring
    _ ≤ a*(u+H)+c*H := Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _
    _ = a*u+(a+c)*H := by ring
    _ ≤ _ := Nat.add_le_add_left ((Nat.mul_le_mul_right H (show a+c ≤4*M by omega)).trans_eq (by ring)) _

private theorem full_cell_capacity {M H Z : ℕ} {E : Finset ℕ} (hM : 0 < M) (hH : 0 < H) (hs : Separated H E)
    (R : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
    (hdata : ∀ p∈R, p.1.2∈Ico M (2*M) ∧ p.2.2∈Ico M (2*M) ∧ p.1.1∈cellStarts E M H Z p.1.2 ∧ p.2.1∈cellStarts E M H Z p.2.2) :
    R.card ≤100*M^2 := by
  let C := R.image (fun p => (p.1.2,p.2.2))
  let I := Ico M (2*M)
  have hsub : C ⊆ I ×ˢ I := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    exact mem_product.mpr ⟨(hdata p hp).1,(hdata p hp).2.1⟩
  have hh := card_le_card hsub
  have hI : I.card=M := by dsimp only [I]; rw [Nat.card_Ico]; omega
  rw [card_product,hI,←sq] at hh
  exact (projected_cell_count hM hH hs R hdata).trans (Nat.mul_le_mul_left _ hh)

/-- Crossed pairs of incidences occupy many upper cells with a dense projection onto the dilation indices. -/
theorem populated_cells {M H N G A : ℕ} (hM : 0 < M) (hH : 0 < H) (hN : 0 < N) (hG : 0 < G)
    (hl : 100 ≤ Real.log M) (hGlog : (G:ℝ) ≤(Real.log M)^A)
    (E Y : Finset ℕ) (hsep : Separated H E) (hx : ∀ x∈E, x ≤ N*G*H) (hY : Y.card ≤ N*G)
    (S : Finset (ℕ×ℕ)) (hS : S ⊆ E ×ˢ Ico M (2*M))
    (hsize : (N:ℝ)*M/(Real.log M)^A ≤ S.card) (base : ℕ×ℕ→ℕ) (hbase : ∀ p∈S, base p∈Y)
    (z v : ℕ→ℂ) (ε : ℝ) (hedge : ∀ p∈S, p.1 ≤ p.2*base p+H ∧ p.2*base p ≤ p.1+H ∧ ‖(z p.1)^p.2-v (base p)‖≤ε) :
    ∃ J ⊆ range (2*N*G+1), (N:ℝ)/(200*((Real.log M)^A)^3) ≤ J.card ∧ ∀ k∈J,
      ∃ R : Finset ((ℕ×ℕ)×(ℕ×ℕ)), (M:ℝ)^2/(Real.log M)^(A*4+2) ≤ R.card ∧
      ∀ p∈R, p.1.2∈Ico M (2*M) ∧ p.2.2∈Ico M (2*M) ∧ p.1.1∈cellStarts E M H (k*(M*H)) p.1.2 ∧
        p.2.1∈cellStarts E M H (k*(M*H)) p.2.2 ∧ ‖(z p.1.1)^p.2.2-(z p.2.1)^p.1.2‖≤2*ε := by
  let l := Real.log (M:ℝ)
  let D := l^A
  let W := M*H
  let pairs := (S ×ˢ S).filter (fun p => base p.1=base p.2)
  let R := pairs.image crossEdge
  let idx := fun p : (ℕ×ℕ)×(ℕ×ℕ) => p.1.2*p.1.1/W
  let K := range (2*N*G+1)
  let B := fun k => R.filter (fun p => idx p=k)
  let t := (M:ℝ)^2/l^(A*4+2)
  let J := K.filter (fun k => t ≤((B k).card:ℝ))
  change 100 ≤ l at hl
  have hD : 0 < D := pow_pos (by linarith : 0 < l) _
  have hm : 0 <(M:ℝ) := by exact_mod_cast hM
  have hn : 0 <(N:ℝ) := by exact_mod_cast hN
  have hW : 0 < W := Nat.mul_pos hM hH
  have hinj : Function.Injective crossEdge := fun p u h => (congrArg crossEdge h : crossEdge (crossEdge p)=crossEdge (crossEdge u))
  have hR : R.card=pairs.card := card_image_of_injective _ hinj
  have hcnt : (S.card:ℝ)^2 ≤ (N:ℝ)*D*R.card := by
    have h : S.card^2 ≤ Y.card*R.card := hR ▸ fiber_collision S base Y hbase
    have hY' : (Y.card:ℝ) ≤ N*D := (by exact_mod_cast hY : (Y.card:ℝ) ≤(N:ℝ)*G).trans
      (mul_le_mul_of_nonneg_left hGlog hn.le)
    exact (by exact_mod_cast h : (S.card:ℝ)^2 ≤ (Y.card:ℝ)*R.card).trans (mul_le_mul_of_nonneg_right hY' (Nat.cast_nonneg _))
  have hlower : (N:ℝ)*M^2/D^3 ≤ R.card := by
    have hs1 := (pow_le_pow_left₀ (by positivity) hsize 2).trans hcnt
    change ((N:ℝ)*M/D)^2 ≤ (N:ℝ)*D*R.card at hs1
    have hsq := mul_le_mul_of_nonneg_right hs1 (sq_nonneg D)
    have he : ((N:ℝ)*M/D)^2*D^2=(N:ℝ)^2*M^2 := by field_simp
    rw [he] at hsq
    apply (div_le_iff₀ (pow_pos hD _)).mpr
    apply le_of_mul_le_mul_left _ hn
    linarith only [hsq]
  have hdetails (p : (ℕ×ℕ)×(ℕ×ℕ)) (hp : p∈R) :
      p.1.2∈Ico M (2*M) ∧ p.2.2∈Ico M (2*M) ∧ p.1.1∈cellStarts E M H (idx p*W) p.1.2 ∧
        p.2.1∈cellStarts E M H (idx p*W) p.2.2 ∧ ‖(z p.1.1)^p.2.2-(z p.2.1)^p.1.2‖≤2*ε := by
    obtain ⟨⟨⟨x,a⟩,u,c⟩,hr,rfl⟩ := mem_image.mp hp
    obtain ⟨hpr,he⟩ := mem_filter.mp hr
    obtain ⟨hea,hec⟩ := mem_product.mp hpr
    obtain ⟨hex,ha⟩ := mem_product.mp (hS hea)
    obtain ⟨heu,hc⟩ := mem_product.mp (hS hec)
    obtain ⟨hax,hxa,hza⟩ := hedge _ hea
    obtain ⟨hcu,huc,hzc⟩ := hedge _ hec
    change base (x,a)=base (u,c) at he
    simp only at hax hxa hza hcu huc hzc
    rw [he] at hax hxa hza
    have hxy := upper_products (mem_Ico.mp ha).2 (mem_Ico.mp hc).2 hax huc
    have hyx := upper_products (mem_Ico.mp hc).2 (mem_Ico.mp ha).2 hcu hxa
    let s := c*x/W*W
    have hlo : s ≤ c*x := Nat.div_mul_le_self _ _
    have hhi : c*x ≤ s+W := by
      have he := Nat.mod_add_div (c*x) W
      have ht := Nat.mod_lt (c*x) hW
      dsimp only [s]; rw [Nat.mul_comm _ W]; omega
    change c∈Ico M (2*M) ∧ a∈Ico M (2*M) ∧ x∈cellStarts E M H s c ∧ u∈cellStarts E M H s a ∧ _
    refine ⟨hc,ha,mem_filter.mpr ⟨hex,by change s ≤ c*x+4*W; omega,by change c*x ≤ s+5*W; omega⟩,
      mem_filter.mpr ⟨heu,by change s ≤ a*u+4*W; change c*x ≤ a*u+4*W at hxy; omega,
        by change a*u ≤ s+5*W; change a*u ≤ c*x+4*W at hyx; omega⟩,?_⟩
    have hdiff := norm_sub_le_norm_sub_add_norm_sub ((z x)^a) (v (base (u,c))) ((z u)^c)
    rw [norm_sub_rev (v (base (u,c))) ((z u)^c)] at hdiff
    exact hdiff.trans ((add_le_add hza hzc).trans_eq (by ring))
  have hmap (p : (ℕ×ℕ)×(ℕ×ℕ)) (hp : p∈R) : idx p∈K := by
    obtain ⟨ha,_,hpos,_,_⟩ := hdetails p hp
    have hmax := hx _ (mem_filter.mp hpos).1
    have hpdt : p.1.2*p.1.1 ≤ (2*N*G)*W := (Nat.mul_le_mul (mem_Ico.mp ha).2.le hmax).trans_eq (by dsimp [W]; ring)
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ W).trans hpdt) hW
  have hB (k : ℕ) {p : (ℕ×ℕ)×(ℕ×ℕ)} (hp : p∈B k) :
      p.1.2∈Ico M (2*M) ∧ p.2.2∈Ico M (2*M) ∧ p.1.1∈cellStarts E M H (k*W) p.1.2 ∧
      p.2.1∈cellStarts E M H (k*W) p.2.2 ∧ ‖(z p.1.1)^p.2.2-(z p.2.1)^p.1.2‖≤2*ε := by
    obtain ⟨hr,he⟩ := mem_filter.mp hp
    simpa only [he] using hdetails p hr
  have hcap (k : ℕ) (_ : k∈K) : ((B k).card:ℝ) ≤100*(M:ℝ)^2 := by
    exact_mod_cast full_cell_capacity hM hH hsep (B k) (fun p hp =>
      ⟨(hB k hp).1,(hB k hp).2.1,(hB k hp).2.2.1,(hB k hp).2.2.2.1⟩)
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hup := large_fibers R idx K hmap ht hcap
  change (R.card:ℝ) ≤(K.card:ℝ)*t+(J.card:ℝ)*(100*(M:ℝ)^2) at hup
  have hK : (K.card:ℝ) ≤3*(N:ℝ)*D := by
    dsimp only [K]; rw [card_range]; push_cast
    have hng : 1 ≤ N*G := Nat.mul_pos hN hG
    have hNGr : (1:ℝ) ≤(N:ℝ)*G := by exact_mod_cast hng
    linarith only [hNGr,mul_le_mul_of_nonneg_left hGlog hn.le]
  have hthin : (K.card:ℝ)*t ≤ ((N:ℝ)*M^2/D^3)/2 := by
    apply (mul_le_mul_of_nonneg_right hK ht).trans
    have hfrac : 3/l^2 ≤1/2 := (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < l))).mpr
      (by nlinarith [sq_nonneg (l-100)])
    calc _ = ((N:ℝ)*M^2/D^3)*(3/l^2) := by
           dsimp only [t,D]; rw [pow_add,pow_mul]; field_simp [pow_ne_zero A (by linarith : l≠0),show l≠0 by linarith]
         _ ≤ _ := (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq (by ring)
  refine ⟨J,filter_subset ..,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (by positivity : 0 <100*(M:ℝ)^2)
    calc _ = ((N:ℝ)*M^2/D^3)/2 := by change (N:ℝ)/(200*D^3)*(100*(M:ℝ)^2)=_; ring
         _ ≤ _ := by linarith only [hlower,hup,hthin]
  · intro k hk
    exact ⟨B k,(mem_filter.mp hk).2,fun _ hp => hB k hp⟩

private theorem popular_key {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (I : Finset ι) (hi : I.Nonempty)
    (f : ι→κ) (K : Finset κ) (hmap : ∀ i∈I, f i∈K) :
    ∃ a∈I.image f, I.card ≤ K.card*(I.filter (fun i => f i=a)).card := by
  let Y := I.image f
  let count := fun a => (I.filter (fun i => f i=a)).card
  obtain ⟨a,ha,hm⟩ := Y.exists_max_image count (hi.image f)
  have hY : Y ⊆ K := by intro y hy; obtain ⟨i,hi,rfl⟩ := mem_image.mp hy; exact hmap i hi
  refine ⟨a,ha,?_⟩
  calc I.card = ∑ b∈Y,count b := card_eq_sum_card_image f I
       _ ≤ ∑ _b∈Y,count a := sum_le_sum hm
       _ = Y.card*count a := by simp
       _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hY)

/-- The linear phase configuration can be lifted to a larger separated family with a single denominator. -/
theorem scale_up_family (A d : ℕ) (hd : 0 < d) : ∃ C : ℕ, ∀ᶠ M : ℕ in Filter.atTop,
    ∀ H N G : ℕ, 0 < H → 0 < N → 0 < G → (G:ℝ) ≤ (Real.log M)^A → ∀ E Y : Finset ℕ,
    Separated H E → (∀ x∈E, x ≤ N*G*H) → Y.card ≤ N*G → ∀ S ⊆ E ×ˢ Ico M (2*M),
    (N:ℝ)*M/(Real.log M)^A ≤ S.card → ∀ base : ℕ×ℕ→ℕ, (∀ p∈S, base p∈Y) →
    ∀ z v : ℕ→ℂ, (∀ x∈E, ‖z x‖=1) → ∀ ε : ℝ, 0 ≤ε → 2*ε ≤ 1/((M:ℝ)^(1/(d:ℝ)))^2 →
    (∀ p∈S, p.1 ≤ p.2*base p+H ∧ p.2*base p ≤ p.1+H ∧ ‖(z p.1)^p.2-v (base p)‖≤ε) →
    ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤(Real.log M)^C ∧ ∃ U : Finset ℕ, Separated (8*(M*H)) U ∧
      (N:ℝ)/(Real.log M)^C ≤ U.card ∧ ∃ w : ℕ→ℂ, ∀ Z∈U, ‖w Z‖=1 ∧ Z ≤2*N*G*(M*H) ∧
      ∃ D ⊆ Ico M (2*M), (M:ℝ)/(Real.log M)^C ≤ D.card ∧ ∀ a∈D, ∃ x∈E,
        Z ≤ a*x+8*(M*H) ∧ a*x ≤ Z+8*(M*H) ∧ ‖(w Z)^a-(z x)^Q‖≤(Real.log M)^C*ε/M := by
  obtain ⟨B,hcell⟩ := scale_up_cell (A*4+2) d hd
  let C := A*3+B+2
  refine ⟨C,?_⟩
  have hlm := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hcell,hlm.eventually_ge_atTop 100,Filter.eventually_ge_atTop (1:ℕ)] with M hlocal hl hM
  intro H N G hH hN hG hGlog E Y hs hx hy S hsub hsize base hbase z v hz ε hε heps hedge
  let l := Real.log (M:ℝ)
  let W := M*H
  have hW : 0 < W := Nat.mul_pos hM hH
  have hn : 0 <(N:ℝ) := by exact_mod_cast hN
  change 100 ≤ l at hl
  have hl1 : 1 ≤ l := by linarith
  have hlp : 0 < l := by linarith
  obtain ⟨J,hJ,hcount,hR⟩ := populated_cells hM hH hN hG hl hGlog E Y hs hx hy S hsub hsize base hbase z v ε hedge
  have hpos : J.Nonempty := card_pos.mp (by exact_mod_cast (show (0:ℝ) < N/(200*(l^A)^3) by positivity).trans_le hcount)
  have data (k : ↥J) : ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤ l^B ∧ ∃ r : ℂ, ‖r‖=1 ∧
      ∃ D ⊆ Ico M (2*M), (M:ℝ)/l^B ≤ D.card ∧ ∀ a∈D, ∃ x∈cellStarts E M H (k.val*W) a,
        ‖(z x)^Q-r^a‖ ≤ l^B*(2*ε)/M := by
    obtain ⟨R,hsize,hp⟩ := hR k.val k.property
    exact hlocal H (k.val*W) hH E hs z hz (2*ε) (by positivity) heps R hsize hp
  choose q hq hqbound root hroot D hD hDsize hocc using data
  let key := fun k : ↥J => (q k, k.val % 8)
  let labels := Icc 1 ⌊l^B⌋₊ ×ˢ range 8
  have hmap (k : ↥J) (_ : k∈J.attach) : key k∈labels :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨hq k,Nat.le_floor (hqbound k)⟩,mem_range.mpr (Nat.mod_lt _ (by norm_num))⟩
  have hattach : J.attach.Nonempty := by obtain ⟨j,hj⟩ := hpos; exact ⟨⟨j,hj⟩,mem_attach _ _⟩
  obtain ⟨pair,hpair,hmajor⟩ := popular_key J.attach hattach key labels hmap
  obtain ⟨s,_,hskey⟩ := mem_image.mp hpair
  let T := J.attach.filter (fun k => key k=pair)
  let U := T.image (fun k => k.val*W)
  have hinj : Function.Injective (fun k : ↥J => k.val*W) := fun _ _ he => Subtype.ext (Nat.eq_of_mul_eq_mul_right hW he)
  have hU : U.card=T.card := card_image_of_injective _ hinj
  have hlabel : (labels.card:ℝ) ≤ l^B*8 := by
    dsimp only [labels]; rw [card_product,Nat.card_Icc,card_range]; simp only [Nat.add_sub_cancel_right,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (pow_nonneg hlp.le _)) (by norm_num)
  have hBC : l^B ≤ l^C := pow_le_pow_right₀ hl1 (by dsimp only [C]; omega)
  have hBC' : 2*l^B ≤ l^C := calc
    _ ≤ l*l^B := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlp.le _)
    _ = l^(B+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [C]; omega)
  have hqeq (k : ↥J) (hk : k∈T) : q k=pair.1 := congrArg Prod.fst (mem_filter.mp hk).2
  have hres (k : ↥J) (hk : k∈T) : k.val % 8 =pair.2 := congrArg Prod.snd (mem_filter.mp hk).2
  have hQ : pair.1=q s := congrArg Prod.fst hskey.symm
  let w := fun Z : ℕ => if h : Z/W∈J then root ⟨Z/W,h⟩ else 1
  have hcenter (k : ↥J) : w (k.val*W)=root k := by simp only [w,Nat.mul_div_left _ hW,dite_eq_left k.property]
  refine ⟨pair.1,hQ ▸ hq s,hQ ▸ (hqbound s).trans hBC,U,?_,?_,w,?_⟩
  · intro x hx u hu hlt
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    have hab : a.val < b.val := Nat.lt_of_mul_lt_mul_right hlt
    have ha8 := Nat.mod_add_div a.val 8
    have hb8 := Nat.mod_add_div b.val 8
    have he := (hres a ha).trans (hres b hb).symm
    have hstep : a.val+8 ≤ b.val := by omega
    simpa only [Nat.add_mul] using Nat.mul_le_mul_right W hstep
  · have hmajor' : (J.card:ℝ) ≤(l^B*8)*(T.card:ℝ) := by
      rw [card_attach] at hmajor
      exact (by exact_mod_cast hmajor : (J.card:ℝ) ≤(labels.card:ℝ)*T.card).trans
        (mul_le_mul_of_nonneg_right hlabel (Nat.cast_nonneg _))
    have hncap := (div_le_iff₀ (by positivity : 0 <200*(l^A)^3)).mp (hcount.trans hmajor')
    have hconst : 1600 ≤ l^2 := by nlinarith [sq_nonneg (l-100)]
    have heq : l^C = (l^A)^3*l^B*l^2 := by dsimp only [C]; rw [pow_add,pow_add,pow_mul]
    rw [hU]
    apply (div_le_iff₀ (pow_pos hlp _)).mpr
    rw [heq]
    linarith only [hncap,mul_le_mul_of_nonneg_right hconst (mul_nonneg (Nat.cast_nonneg T.card)
      (mul_nonneg (pow_nonneg (pow_nonneg hlp.le A) 3) (pow_nonneg hlp.le B)))]
  · intro Z hZ
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hZ
    rw [hcenter]
    have hkK := Nat.le_of_lt_succ (mem_range.mp (hJ k.property))
    refine ⟨hroot k,Nat.mul_le_mul_right W hkK,D k,hD k,?_,?_⟩
    · exact (div_le_div_of_nonneg_left (Nat.cast_nonneg M) (pow_pos hlp _) hBC).trans (hDsize k)
    · intro a ha
      obtain ⟨x,hx,he⟩ := hocc k a ha
      obtain ⟨hxE,h₁,h₂⟩ := mem_filter.mp hx
      refine ⟨x,hxE,?_,?_,?_⟩
      · change k.val*W ≤ a*x+4*W at h₁; change k.val*W ≤ a*x+8*W; omega
      · change a*x ≤ k.val*W+5*W at h₂; change a*x ≤ k.val*W+8*W; omega
      · rw [norm_sub_rev,←hqeq k hk]
        apply he.trans
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
        linarith only [mul_le_mul_of_nonneg_right hBC' hε]

private theorem product_image_energy (F : Finset (ℕ×ℕ)) {A B : ℕ}
    (hF : F ⊆ Icc 1 B ×ˢ Icc 1 A) :
    let T := F.image (fun p => p.1*p.2)
    T ⊆ Ioc 0 (A*B) ∧ (F.card:ℝ)^2 ≤ (T.card:ℝ)*((A*B:ℕ):ℝ)*(1+Real.log (A*B:ℕ))^3 := by
  let prod := fun p : ℕ×ℕ => p.1*p.2
  let T := F.image prod
  let row := fun n => F.filter (fun p => prod p=n)
  have hsub : T ⊆ Ioc 0 (A*B) := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨hb,ha⟩ := mem_product.mp (hF hp)
    obtain ⟨hb₀,hb'⟩ := mem_Icc.mp hb
    obtain ⟨ha₀,ha'⟩ := mem_Icc.mp ha
    exact mem_Ioc.mpr ⟨Nat.mul_pos hb₀ ha₀,(Nat.mul_le_mul hb' ha').trans_eq (Nat.mul_comm ..)⟩
  have hcount (n : ℕ) (hn : n∈T) : (row n).card ≤ n.divisors.card := by
    have hp : 0 < n := (mem_Ioc.mp (hsub hn)).1
    have hinj : Set.InjOn Prod.fst (↑(row n) : Set (ℕ×ℕ)) := by
      rintro ⟨u,a⟩ hu ⟨v,b⟩ hv he
      change u=v at he
      subst v
      have huu := (mem_Icc.mp (mem_product.mp (hF (mem_filter.mp hu).1)).1).1
      have hid := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      exact Prod.ext rfl (Nat.mul_left_cancel huu hid)
    have hmap : (row n).image Prod.fst ⊆ n.divisors := by
      intro k hk
      obtain ⟨p,hp',rfl⟩ := mem_image.mp hk
      exact Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp').2.symm⟩,hp.ne'⟩
    have h := card_le_card hmap
    rwa [card_image_of_injOn hinj] at h
  have hnum : F.card ≤∑ n∈T,n.divisors.card := (card_eq_sum_card_image prod F).le.trans (sum_le_sum hcount)
  have hreal : (F.card:ℝ) ≤∑ n∈T,(n.divisors.card:ℝ) := by exact_mod_cast hnum
  have hcs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun n => (n.divisors.card:ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  have ht := sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => (n.divisors.card:ℝ)^2) hsub (fun _ _ _ => sq_nonneg _)
  refine ⟨hsub,(pow_le_pow_left₀ (Nat.cast_nonneg _) hreal 2).trans (hcs.trans ?_)⟩
  exact (mul_le_mul_of_nonneg_left (ht.trans (DivisorSquareMean.sum_card_divisors_sq_le_log (A*B))) (Nat.cast_nonneg T.card)).trans_eq (by ring)

/-- Composing two dilation relations loses the divisor mean square when distinct paths have the same product. -/
theorem compose_dilation_links {A B H₁ H₂ q₁ q₂ Z : ℕ} (I : Finset ℕ) (hI : I ⊆ Icc 1 B)
    (J : ℕ→Finset ℕ) (hJ : ∀ b∈I, J b ⊆ Icc 1 A) (mid : ℕ→ℕ) (lowPt : ℕ→ℕ→ℕ)
    (w : ℂ) (v u : ℕ→ℂ) (hw : ‖w‖=1) (hv : ∀ y, ‖v y‖=1) (hu : ∀ x, ‖u x‖=1)
    {ε η : ℝ} (houter : ∀ b∈I, Z ≤ b*mid b+H₂ ∧ b*mid b ≤ Z+H₂ ∧ ‖w^b-(v (mid b))^q₂‖≤η)
    (hinner : ∀ b∈I, ∀ a∈J b, mid b ≤ a*lowPt b a+H₁ ∧ a*lowPt b a ≤ mid b+H₁ ∧ ‖(v (mid b))^a-(u (lowPt b a))^q₁‖≤ε) :
    ∃ T ⊆ Ioc 0 (A*B), (∑ b∈I,((J b).card:ℝ))^2 ≤ (T.card:ℝ)*((A*B:ℕ):ℝ)*(1+Real.log (A*B:ℕ))^3 ∧
      ∀ m∈T, ∃ b∈I, ∃ a∈J b, b*a=m ∧ Z ≤ m*lowPt b a+b*H₁+H₂ ∧ m*lowPt b a ≤ Z+b*H₁+H₂ ∧
        ‖w^m-(u (lowPt b a))^(q₁*q₂)‖≤ a*η+q₂*ε := by
  let F := (I ×ˢ Icc 1 A).filter (fun p => p.2∈J p.1)
  have hsub : F ⊆ Icc 1 B ×ˢ Icc 1 A := by
    intro p hp
    obtain ⟨hb,ha⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨hI hb,ha⟩
  let T := F.image (fun p => p.1*p.2)
  obtain ⟨hT,hbudget⟩ := product_image_energy F hsub
  have hcard : F.card=∑ b∈I,(J b).card := by
    apply (incidence_rows I (Icc 1 A) (fun b a => a∈J b)).trans
    apply sum_congr rfl
    intro b hb
    apply congrArg card
    ext a
    simp only [mem_filter,and_iff_right_iff_imp]; exact fun ha => hJ b hb ha
  refine ⟨T,hT,?_,?_⟩
  · have he : (F.card:ℝ) = ∑ b∈I,((J b).card:ℝ) := by exact_mod_cast hcard
    rwa [←he]
  · intro m hm
    obtain ⟨⟨b,a⟩,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨hpair,ha⟩ := mem_filter.mp hp
    have hb := (mem_product.mp hpair).1
    obtain ⟨hz₁,hz₂,hw'⟩ := houter b hb
    obtain ⟨hy₁,hy₂,hv'⟩ := hinner b hb a ha
    let x := lowPt b a
    have hpos₁ : Z ≤ b*a*x+b*H₁+H₂ := by
      apply hz₁.trans
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left b hy₁) H₂).trans_eq (by dsimp only [x]; ring)
    have hpos₂ : b*a*x ≤ Z+b*H₁+H₂ := by
      calc _ = b*(a*x) := by ring
           _ ≤ b*(mid b+H₁) := Nat.mul_le_mul_left b hy₂
           _ ≤ _ := by rw [Nat.mul_add]; omega
    refine ⟨b,hb,a,ha,rfl,hpos₁,hpos₂,?_⟩
    have h₁ := (unit_power (by rw [norm_pow,hw,one_pow]) (by rw [norm_pow,hv,one_pow]) a).trans
      (mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg a))
    have h₂ := (unit_power (by rw [norm_pow,hv,one_pow]) (by rw [norm_pow,hu,one_pow]) q₂).trans
      (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg q₂))
    change ‖w^(b*a)-(u x)^(q₁*q₂)‖≤ _
    rw [pow_mul,pow_mul]
    rw [←pow_mul (v (mid b)),Nat.mul_comm q₂ a,pow_mul] at h₁
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

private theorem completion_scale (r : ℕ) : ∀ᶠ M : ℕ in Filter.atTop,
    (((2*M:ℕ)^(r+1):ℕ):ℝ)*(1+Real.log ((2*M:ℕ)^(r+1):ℕ))^3 ≤ (M:ℝ)^(r+1)*(Real.log M)^7 := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [(Real.tendsto_log_atTop.comp hn).eventually_ge_atTop (max ((2:ℝ)^(r+1)) (3*((r:ℝ)+2))),
    Filter.eventually_ge_atTop (2:ℕ)] with M hlog hM
  let l := Real.log (M:ℝ)
  have hp : 0 <(M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h₂ : (2:ℝ)^(r+1) ≤ l := le_of_max_le_left hlog
  have h₃ : 3*((r:ℝ)+2) ≤ l := le_of_max_le_right hlog
  have hl : 1 ≤ l := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  have harg : 1+Real.log ((2*M:ℕ)^(r+1):ℕ) ≤ l^2 := by
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hp.ne']
    push_cast
    change 1+((r:ℝ)+1)*(Real.log 2+l) ≤ l^2
    have he := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ l by linarith only [Real.log_two_lt_d9,hl]) (show 0 ≤(r:ℝ)+1 by positivity)
    nlinarith only [he,hl,mul_le_mul_of_nonneg_right h₃ (by linarith : 0 ≤ l),mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (by linarith : 0 ≤ l)]
  have hcoeff : (((2*M:ℕ)^(r+1):ℕ):ℝ) ≤ l*(M:ℝ)^(r+1) := by
    rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  have harg0 : 0 ≤ 1+Real.log ((2*M:ℕ)^(r+1):ℕ) := by linarith [Real.log_natCast_nonneg ((2*M:ℕ)^(r+1))]
  calc _ ≤ (l*(M:ℝ)^(r+1))*(l^2)^3 := mul_le_mul hcoeff (pow_le_pow_left₀ harg0 harg 3) (pow_nonneg harg0 _) (by positivity)
       _ = _ := by ring

/-- A seed records incidences pointing down one scale from the specified upper family. -/
def ScaleSeed (M H N G A : ℕ) (E : Finset ℕ) (z : ℕ→ℂ) (ε : ℝ) : Prop :=
  ∃ Y : Finset ℕ, Y.card ≤ N*G ∧ ∃ S ⊆ E ×ˢ Ico M (2*M), (N:ℝ)*M/(Real.log M)^A ≤ S.card ∧
    ∃ base : ℕ×ℕ→ℕ, (∀ p∈S, base p∈Y) ∧ ∃ v : ℕ→ℂ, ∀ p∈S,
      p.1 ≤ p.2*base p+H ∧ p.2*base p ≤ p.1+H ∧ ‖(z p.1)^p.2-v (base p)‖≤ε

private theorem prepare_next_seed {M H N G A C : ℕ} (hM : 0 < M) (hH : 0 < H) (hN : 0 < N) (hG : 0 < G)
    (hl : 2 ≤ Real.log M) (hGlog : (G:ℝ) ≤(Real.log M)^A) (E U : Finset ℕ) (hs : Separated H E) (hspan : ∀ x∈E, x ≤ N*G*H)
    {Q : ℕ} {ε : ℝ} (z v : ℕ→ℂ) (hcount : (N:ℝ)/(Real.log M)^C ≤ U.card)
    (hdata : ∀ Z∈U, ∃ D ⊆ Ico M (2*M), (M:ℝ)/(Real.log M)^C ≤ D.card ∧ ∀ a∈D, ∃ x∈E,
      Z ≤ a*x+8*(M*H) ∧ a*x ≤ Z+8*(M*H) ∧ ‖(v Z)^a-(z x)^Q‖≤(Real.log M)^C*ε/M) :
    ∃ D : ℕ→Finset ℕ, ∃ lowPt : ℕ→ℕ→ℕ, (∀ Z, D Z ⊆ Ico M (2*M)) ∧
      (∀ Z∈U, (M:ℝ)/(Real.log M)^C ≤(D Z).card ∧ ∀ a∈D Z, lowPt Z a∈E ∧
        Z ≤ a*lowPt Z a+8*(M*H) ∧ a*lowPt Z a ≤ Z+8*(M*H) ∧ ‖(v Z)^a-(z (lowPt Z a))^Q‖≤(Real.log M)^C*ε/M) ∧
      (2*G:ℕ) ≤⌊(Real.log M)^(2*C+A+3)⌋₊ ∧
      ScaleSeed M (8*(M*H)) N (2*G) (2*C+A+3) U v ((Real.log M)^C*ε/M) := by
  let l := Real.log (M:ℝ)
  let I := Ico M (2*M)
  have hlp : 0 < l := by change 2 ≤ l at hl; linarith
  have hl1 : 1 ≤ l := by change 2 ≤ l at hl; linarith
  have extract (Z : ℕ) : ∃ D ⊆ I, ∃ f : ℕ→ℕ, Z∈U → (M:ℝ)/l^C ≤ D.card ∧ ∀ a∈D, f a∈E ∧
      Z ≤ a*f a+8*(M*H) ∧ a*f a ≤ Z+8*(M*H) ∧ ‖(v Z)^a-(z (f a))^Q‖≤ l^C*ε/M := by
    by_cases h : Z∈U
    · obtain ⟨D,hD,hc,hgood⟩ := hdata Z h
      let f := fun a : ℕ => if ha : a∈D then (hgood a ha).choose else 0
      refine ⟨D,hD,f,fun _ => ⟨hc,?_⟩⟩
      intro a ha
      simpa only [f,dite_eq_left ha] using (hgood a ha).choose_spec
    · exact ⟨∅,empty_subset _,fun _ => 0,fun he => (h he).elim⟩
  choose D hD f hgood using extract
  let S := (U ×ˢ I).filter (fun p => p.2∈D p.1)
  have hScard : S.card=∑ x∈U,(D x).card := by
    apply (incidence_rows U I (fun x a => a∈D x)).trans
    apply sum_congr rfl
    intro x _
    apply congrArg card
    ext a; simp only [mem_filter,and_iff_right_iff_imp]; exact fun ha => hD x ha
  have hsource : (N:ℝ)*M/l^(2*C) ≤ (S.card:ℝ) := calc
    _ = ((N:ℝ)/l^C)*((M:ℝ)/l^C) := by rw [Nat.mul_comm 2 C,pow_mul]; ring
    _ ≤ (U.card:ℝ)*((M:ℝ)/l^C) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = ∑ _x∈U,(M:ℝ)/l^C := by simp
    _ ≤ ∑ x∈U,((D x).card:ℝ) := sum_le_sum (fun x hx => (hgood x hx).1)
    _ = _ := by exact_mod_cast hScard.symm
  have hcardE : E.card ≤ N*(2*G) := by
    have hh := separated_diameter (k:=N*G) hH hs (fun s _ x hx => (hspan x hx).trans (Nat.le_add_left _ s))
    have hng : 1 ≤ N*G := Nat.mul_pos hN hG
    rw [show N*(2*G)=2*(N*G) by ring]; omega
  have hG' : ((2*G:ℕ):ℝ) ≤ l^(2*C+A+3) := calc
    _ ≤ l*l^A := by push_cast; exact mul_le_mul hl hGlog (Nat.cast_nonneg _) hlp.le
    _ = l^(A+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ hl1 (by omega)
  refine ⟨D,f,hD,hgood,Nat.le_floor hG',E,hcardE,S,filter_subset ..,?_,fun p => f p.1 p.2,?_,fun x => (z x)^Q,?_⟩
  · apply le_trans _ hsource
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hlp _) (pow_le_pow_right₀ hl1 (by omega))
  · intro p hp
    obtain ⟨hprod,ha⟩ := mem_filter.mp hp
    exact (hgood p.1 (mem_product.mp hprod).1).2 p.2 ha |>.1
  · intro p hp
    obtain ⟨hprod,ha⟩ := mem_filter.mp hp
    exact ((hgood p.1 (mem_product.mp hprod).1).2 p.2 ha).2

/-- Repeating the lift a fixed number of times links one upper phase directly to many distinct products over the original starts. -/
theorem iterated_links (r A d : ℕ) (hd : 0 < d) : ∃ B : ℕ, ∀ᶠ M : ℕ in Filter.atTop,
    ∀ H N G : ℕ, 0 < H → 0 < N → 0 < G → (G:ℝ) ≤(Real.log M)^A → ∀ E : Finset ℕ, Separated H E →
    (∀ x∈E, x ≤ N*G*H) → ∀ z : ℕ→ℂ, (∀ x, ‖z x‖=1) → ∀ ε : ℝ, 0 ≤ε → 2*ε ≤1/((M:ℝ)^(1/(d:ℝ)))^2 →
    ScaleSeed M H N G A E z ε → ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) ≤(Real.log M)^B ∧ ∃ Z : ℕ, Z ≤ N*G*(16*M)^r*H ∧
      ∃ w : ℂ, ‖w‖=1 ∧ ∃ T ⊆ Icc (M^r) ((2*M)^r), (M:ℝ)^r/(Real.log M)^B ≤ T.card ∧
      ∀ m∈T, ∃ x∈E, Z ≤ m*x+(r+1)*(8*M)^r*H ∧ m*x ≤ Z+(r+1)*(8*M)^r*H ∧
        ‖w^m-(z x)^Q‖≤(Real.log M)^B*ε/M := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  induction r generalizing A with
  | zero =>
    refine ⟨0,?_⟩
    filter_upwards [(Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1,Filter.eventually_ge_atTop (1:ℕ)] with M hl hM
    intro H N G hH hN hG hlog E hsep hspan z hz ε hε heps hseed
    obtain ⟨Y,hY,S,hS,hcard,base,hbase,v,hdata⟩ := hseed
    have hm : 0 <(M:ℝ) := by exact_mod_cast hM
    have hnr : 0 <(N:ℝ) := by exact_mod_cast hN
    have hlp : 0 < Real.log (M:ℝ) := by change 1 ≤ Real.log (M:ℝ) at hl; linarith
    have hne : S.Nonempty := card_pos.mp (by exact_mod_cast (show 0 <(N:ℝ)*M/(Real.log M)^A by positivity).trans_le hcard)
    obtain ⟨p,hp⟩ := hne
    have hx := (mem_product.mp (hS hp)).1
    refine ⟨1,by decide,by simp,p.1,by simpa using hspan _ hx,z p.1,hz _,{1},by simp,by simp,?_⟩
    intro m hmem
    obtain rfl := mem_singleton.mp hmem
    refine ⟨p.1,hx,by simp,by simp,?_⟩
    simp only [pow_one,sub_self,norm_zero,pow_zero,one_mul]; positivity
  | succ r ih =>
    obtain ⟨C,hC⟩ := scale_up_family A d hd
    obtain ⟨B,hB⟩ := ih (2*C+A+3)
    let K := 2*(B+C)+8
    refine ⟨K,?_⟩
    filter_upwards [hC,hB,completion_scale r,hn.eventually (ThinBoundary.eventual_log_power C 1 1 (by norm_num)),
      (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 3,Filter.eventually_ge_atTop (1:ℕ)]
      with M hup hrec hcomplete hgrow hl hM
    intro H N G hH hN hG hGlog E hsep hspan z hz ε hε heps hseed
    let l := Real.log (M:ℝ)
    change 3 ≤ l at hl
    have hlp : 0 < l := by linarith
    have hl1 : 1 ≤ l := by linarith
    have hmr : 0 <(M:ℝ) := by exact_mod_cast hM
    have hM1 : 1 ≤(M:ℝ) := by exact_mod_cast hM
    have hlM : l^C ≤ M := by simpa only [Real.rpow_one,one_mul] using hgrow
    obtain ⟨Y,hY,R,hR,hRsize,base,hbase,v,hinc⟩ := hseed
    obtain ⟨q₁,hq₁,hq₁size,U,hsepU,hUsize,w,hdata⟩ := hup H N G hH hN hG hGlog E Y hsep hspan hY R hR hRsize
      base hbase z v (fun x _ => hz x) ε hε heps hinc
    let H₁ := 8*(M*H)
    let δ := l^C*ε/M
    let w' := fun y => if y∈U then w y else 1
    have hw' (y : ℕ) : ‖w' y‖=1 := by
      by_cases h : y∈U
      · simpa only [w',ite_eq_left h] using (hdata y h).1
      · simp only [w',ite_eq_right h,norm_one]
    have htransfer (y : ℕ) (hy : y∈U) := (hdata y hy).2.2
    obtain ⟨Dant,lowPt,hD,hlinks,hGfloor,hseed'⟩ := prepare_next_seed hM hH hN hG (by change 2 ≤ l; linarith)
      hGlog E U hsep hspan (Q:=q₁) (ε:=ε) z w' hUsize (fun y hy => by simpa only [w',ite_eq_left hy] using htransfer y hy)
    have hGsize : ((2*G:ℕ):ℝ) ≤ l^(2*C+A+3) := (Nat.cast_le.mpr hGfloor).trans (Nat.floor_le (pow_nonneg hlp.le _))
    have hmax (y : ℕ) (hy : y∈U) : y ≤ N*(2*G)*H₁ := by
      apply (hdata y hy).2.1.trans
      dsimp only [H₁]; nlinarith [Nat.zero_le (N*G*M*H)]
    have hδ : δ ≤ε := (div_le_iff₀ hmr).mpr (by linarith only [mul_le_mul_of_nonneg_right hlM hε])
    obtain ⟨q₂,hq₂,hq₂size,Z,hZ,wZ,hwZ,I,hI,hIsize,houter⟩ := hrec H₁ N (2*G) (Nat.mul_pos (by decide) (Nat.mul_pos hM hH))
      hN (Nat.mul_pos (by decide) hG) hGsize U hsepU hmax w' hw' δ (by dsimp only [δ]; positivity)
      ((mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤2)).trans heps) hseed'
    let mid := fun b : ℕ => if hb : b∈I then (houter b hb).choose else 0
    have info (b : ℕ) (hb : b∈I) : mid b∈U ∧ Z ≤ b*mid b+(r+1)*(8*M)^r*H₁ ∧ b*mid b ≤ Z+(r+1)*(8*M)^r*H₁ ∧
        ‖wZ^b-(w' (mid b))^q₂‖≤ l^B*δ/M := by simpa only [mid,dite_eq_left hb] using (houter b hb).choose_spec
    let J := fun b => Dant (mid b)
    let low := fun b => lowPt (mid b)
    have hIone : I ⊆ Icc 1 ((2*M)^r) := fun b hb => mem_Icc.mpr
      ⟨(show 1 ≤ M^r from Nat.succ_le_of_lt (pow_pos (show 0 < M by omega) r)).trans (mem_Icc.mp (hI hb)).1,(mem_Icc.mp (hI hb)).2⟩
    have hJone (b : ℕ) (_ : b∈I) : J b ⊆ Icc 1 (2*M) := fun a ha => mem_Icc.mpr
      ⟨hM.trans (mem_Ico.mp (hD (mid b) ha)).1,(mem_Ico.mp (hD (mid b) ha)).2.le⟩
    obtain ⟨T,hT,hTnum,hpaths⟩ := compose_dilation_links I hIone J hJone mid low wZ w' z hwZ hw' hz
      (fun b hb => (info b hb).2) (fun b hb a ha => ((hlinks _ (info b hb).1).2 a ha).2)
    have hsum : (M:ℝ)^(r+1)/l^(B+C) ≤∑ b∈I,((J b).card:ℝ) := calc
      _ = ((M:ℝ)^r/l^B)*((M:ℝ)/l^C) := by rw [pow_succ,pow_add]; ring
      _ ≤ (I.card:ℝ)*((M:ℝ)/l^C) := mul_le_mul_of_nonneg_right hIsize (by positivity)
      _ = ∑ _b∈I,(M:ℝ)/l^C := by simp
      _ ≤ _ := sum_le_sum (fun b hb => (hlinks _ (info b hb).1).1)
    have he : (2*M)*((2*M)^r)=(2*M)^(r+1) := by rw [pow_succ,Nat.mul_comm]
    rw [he] at hTnum hT
    have hcount : (M:ℝ)^(r+1)/l^K ≤ T.card := by
      have hpow := (pow_le_pow_left₀ (by positivity) hsum 2).trans hTnum
      have hc := mul_le_mul_of_nonneg_left hcomplete (Nat.cast_nonneg T.card)
      have hh : ((M:ℝ)^(r+1)/l^(B+C))^2 ≤ (T.card:ℝ)*((M:ℝ)^(r+1)*l^7) := by
        apply hpow.trans
        simpa only [mul_assoc] using hc
      have Hpos := pow_pos hmr (r+1)
      apply (div_le_iff₀ (pow_pos hlp _)).mpr
      apply le_of_mul_le_mul_left _ Hpos
      have htmp := mul_le_mul_of_nonneg_right hh (sq_nonneg (l^(B+C)))
      have hnorm : ((M:ℝ)^(r+1)/l^(B+C))^2*(l^(B+C))^2=((M:ℝ)^(r+1))^2 := by field_simp
      rw [hnorm] at htmp
      have hK : l^7*(l^(B+C))^2 ≤ l^K := calc _ = l^((B+C)*2+7) := by rw [pow_add l ((B+C)*2) 7,pow_mul l (B+C) 2,mul_comm]
                                               _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega)
      linarith only [htmp,mul_le_mul_of_nonneg_left hK (mul_nonneg Hpos.le (Nat.cast_nonneg T.card))]
    have hQ : ((q₁*q₂:ℕ):ℝ) ≤ l^K := calc
      _ ≤ l^C*l^B := by rw [Nat.cast_mul]; exact mul_le_mul hq₁size hq₂size (Nat.cast_nonneg _) (pow_nonneg hlp.le _)
      _ = l^(C+B) := (pow_add ..).symm
      _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega)
    have hTsub : T ⊆ Icc (M^(r+1)) ((2*M)^(r+1)) := by
      intro m hm
      obtain ⟨b,hb,a,ha,hprod,_⟩ := hpaths m hm
      rw [←hprod]
      refine mem_Icc.mpr ⟨?_,?_⟩
      · rw [pow_succ]; exact Nat.mul_le_mul (mem_Icc.mp (hI hb)).1 (mem_Ico.mp (hD _ ha)).1
      · rw [hprod]; exact (mem_Ioc.mp (hT hm)).2
    refine ⟨q₁*q₂,Nat.mul_pos hq₁ hq₂,hQ,Z,hZ.trans_eq (by dsimp only [H₁]; rw [pow_succ]; ring),wZ,hwZ,T,hTsub,hcount,?_⟩
    intro m hm
    obtain ⟨b,hb,a,ha,_,hp,hp',hphase⟩ := hpaths m hm
    have hbR := (mem_Icc.mp (hI hb)).2
    have hbscale : b ≤(8*M)^r := hbR.trans (Nat.pow_le_pow_left (by omega : 2*M ≤8*M) r)
    have hlength : b*H₁+(r+1)*(8*M)^r*H₁ ≤ (r+1+1)*(8*M)^(r+1)*H := calc
      _ ≤ (8*M)^r*H₁+(r+1)*(8*M)^r*H₁ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hbscale) _
      _ = _ := by dsimp only [H₁]; rw [pow_succ]; ring
    have haphys : (a:ℝ) ≤ 2*M := by exact_mod_cast (mem_Ico.mp (hD _ ha)).2.le
    have htol : 3*l^(B+C) ≤ l^K := calc
      _ ≤ l*l^(B+C) := mul_le_mul_of_nonneg_right hl (pow_nonneg hlp.le _)
      _ = l^(B+C+1) := by rw [pow_succ,mul_comm]
      _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega)
    refine ⟨low b a,((hlinks _ (info b hb).1).2 a ha).1,?_,?_,?_⟩
    · exact (hp.trans_eq (Nat.add_assoc ..)).trans (Nat.add_le_add_left hlength _)
    · exact (hp'.trans_eq (Nat.add_assoc ..)).trans (Nat.add_le_add_left hlength _)
    · apply hphase.trans
      calc _ ≤ (2*(M:ℝ))*(l^B*δ/M)+l^B*δ := add_le_add
             (mul_le_mul_of_nonneg_right haphys (by dsimp only [δ]; positivity)) (mul_le_mul_of_nonneg_right hq₂size (by dsimp only [δ]; positivity))
           _ = (3*l^(B+C))*ε/M := by dsimp only [δ]; rw [pow_add]; field_simp; ring
           _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htol hε) hmr.le

/-- Dense dilation products in a common upper cell determine one logarithmic derivative on many original starts. -/
theorem paths_to_profile {X D L Z Q : ℕ} (hX : 0 < X) (hL : 0 < L) (hgeom : 2*D < X*L)
    (E P : Finset ℕ) (hE : ∀ x∈E, X ≤ x) (hP : P.Nonempty) (z : ℕ→ℂ) (hz : ∀ x∈E, ‖z x‖=1)
    {w : ℂ} (hw : ‖w‖=1) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hden : δ*(L:ℝ)*E.card ≤ P.card) (hsize : 4 ≤ δ*(L:ℝ)) (hsmall : (recurrenceSize (δ/2):ℝ)*(2*ε) ≤ 1/2)
    (hpaths : ∀ m∈P, ∃ x∈E, Z ≤ m*x+D ∧ m*x ≤ Z+D ∧ ‖w^m-(z x)^Q‖ ≤ ε) :
    ∃ q : ℕ, 0 < q ∧ q < recurrenceSize (δ/2) ∧ ∃ T : ℝ, |T| ≤ Z*(32*q*ε/(δ*L)) ∧
      ∃ F ⊆ E, P.card ≤ L*F.card ∧ ∀ x∈F,
        ‖(z x)^(Q*q)-Complex.exp (Complex.I*((T/(x:ℝ):ℝ):ℂ))‖ ≤ q*ε+(D:ℝ)/X*(32*q*ε/(δ*L)) := by
  let f := fun m : ℕ => if hm : m∈P then (hpaths m hm).choose else 0
  have hf (m : ℕ) (hm : m∈P) : f m∈E ∧ Z ≤ m*f m+D ∧ m*f m ≤ Z+D ∧ ‖w^m-(z (f m))^Q‖ ≤ ε := by
    simpa only [f,dite_eq_left hm] using (hpaths m hm).choose_spec
  let row := fun x => P.filter (fun m => f m=x)
  let F := P.image f
  have hsub : F ⊆ E := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    exact (hf m hm).1
  have hrow (x : ℕ) (hx : x∈F) : ∃ y : ℕ, row x ⊆ Ico y (y+L) := by
    obtain ⟨m,hm,he⟩ := mem_image.mp hx
    have hne : (row x).Nonempty := ⟨m,mem_filter.mpr ⟨hm,he⟩⟩
    let y := (row x).min' hne
    have hy : y∈row x := min'_mem _ _
    have hyl := (hf y (mem_filter.mp hy).1).2.1
    rw [(mem_filter.mp hy).2] at hyl
    refine ⟨y,?_⟩
    intro n hn
    have hnu := (hf n (mem_filter.mp hn).1).2.2.1
    rw [(mem_filter.mp hn).2] at hnu
    have hxl := hgeom.trans_le (Nat.mul_le_mul_right _ (hE _ (hsub hx)))
    have htop : n*x < (y+L)*x := by
      rw [Nat.add_mul,Nat.mul_comm L x]
      omega
    exact mem_Ico.mpr ⟨min'_le _ _ hn,lt_of_not_ge (fun h => htop.not_ge (Nat.mul_le_mul_right _ h))⟩
  have hcap : P.card ≤ L*F.card := calc
    _ = ∑ x∈F,(row x).card := card_eq_sum_card_fiberwise (fun m hm => mem_image_of_mem f hm)
    _ ≤ ∑ _x∈F,L := sum_le_sum (fun x hx => by
        obtain ⟨y,hy⟩ := hrow x hx
        simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using card_le_card hy)
    _ = _ := by simp [Nat.mul_comm]
  obtain ⟨x,hx,hrich⟩ := popular_key P hP f E (fun m hm => (hf m hm).1)
  have hEc : 0 < (E.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨x,hsub hx⟩
  have hrich' : δ*(L:ℝ) ≤ (row x).card := by
    apply le_of_mul_le_mul_right _ hEc
    have h : (P.card:ℝ) ≤ (E.card:ℝ)*(row x).card := by exact_mod_cast hrich
    linarith only [h,hden]
  obtain ⟨y,hy⟩ := hrow x hx
  obtain ⟨q,hq,hqcap,T,hT,hprofile⟩ := inverse_coordinate_profile hL (row x) hy hδ hδ1 hε hsize hrich' hsmall hw
    (fun m hm => by simpa only [(mem_filter.mp hm).2] using (hf m (mem_filter.mp hm).1).2.2.2) (Z:ℝ) (Nat.cast_nonneg Z)
  refine ⟨q,hq,hqcap,T,hT,F,hsub,hcap,?_⟩
  intro u hu
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
  obtain ⟨hE',hleft,hright,hphase⟩ := hf m hm
  let x' := f m
  have hxp : 0 < (X:ℝ) := by exact_mod_cast hX
  have hxu : (X:ℝ) ≤ x' := by exact_mod_cast hE _ hE'
  have hpos := hxp.trans_le hxu
  have hnorm : ‖(z x')^Q‖=1 := by rw [norm_pow,hz _ hE',one_pow]
  have hdis : |(m:ℝ)-(Z:ℝ)/x'| ≤ (D:ℝ)/X := by
    have hcross : |(m:ℝ)*x'-Z| ≤ D := abs_le.mpr ⟨by
        have h : (Z:ℝ) ≤ (m:ℝ)*x'+D := by exact_mod_cast hleft
        linarith,by
        have h : (m:ℝ)*x' ≤ (Z:ℝ)+D := by exact_mod_cast hright
        linarith⟩
    have he : (m:ℝ)-(Z:ℝ)/x'=((m:ℝ)*x'-Z)/x' := by field_simp
    rw [he,abs_div,abs_of_pos hpos]
    exact (div_le_div_of_nonneg_right hcross hpos.le).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg D) hxp hxu)
  rw [pow_mul]
  have hnn : 0 ≤ 32*(q:ℝ)*ε/(δ*L) := div_nonneg (mul_nonneg (by positivity) hε) (mul_nonneg hδ.le (Nat.cast_nonneg L))
  exact (hprofile (x':ℝ) m ((z x')^Q) hnorm hphase).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hdis hnn))

/-- Every large interval starting in a separated family forces all preceding starts in its unit of length to be exceptional. -/
theorem separated_prefix_exceptions {X H : ℕ} (F bad : Finset ℕ) (hF : F ⊆ Ico X (2*X)) (hs : Separated H F)
    (f : ℕ→ℕ→ℂ) {B : ℝ} (hlarge : ∀ x∈F, ∃ t ≤ H, 2*B < ‖∑ n∈Ioc x (x+t),f x n‖)
    (hgood : ∀ x∈F, ∀ y∈Ico X (2*X), y∉bad → ∀ j ≤ 2*H, ‖∑ n∈Ioc y (y+j),f x n‖ ≤ B) :
    H*(F.card-1) ≤ bad.card := by
  let G := F.filter (fun x => X+H ≤ x)
  let cell := fun x : ℕ => Ioc (x-H) x
  have hsmall : (F \ G).card ≤ 1 := card_le_one.mpr (by
    intro x hx y hy
    obtain ⟨hxf,hxg⟩ := mem_sdiff.mp hx
    obtain ⟨hyf,hyg⟩ := mem_sdiff.mp hy
    have hxl := (mem_Ico.mp (hF hxf)).1
    have hyl := (mem_Ico.mp (hF hyf)).1
    have hxu : x < X+H := lt_of_not_ge (fun h => hxg (mem_filter.mpr ⟨hxf,h⟩))
    have hyu : y < X+H := lt_of_not_ge (fun h => hyg (mem_filter.mpr ⟨hyf,h⟩))
    rcases lt_trichotomy x y with h | h | h
    · have he := hs x hxf y hyf h; omega
    · exact h
    · have he := hs y hyf x hxf h; omega)
  have hcnt : F.card-1 ≤ G.card := by
    have h := card_sdiff_add_card_eq_card (show G ⊆ F from filter_subset ..)
    omega
  have hsub : G.biUnion cell ⊆ bad := by
    intro y hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    obtain ⟨hxf,hfloor⟩ := mem_filter.mp hx
    obtain ⟨hyl,hyu⟩ := mem_Ioc.mp hy
    have hx2 := (mem_Ico.mp (hF hxf)).2
    have hyI : y∈Ico X (2*X) := mem_Ico.mpr ⟨by omega,by omega⟩
    by_contra hnot
    obtain ⟨t,ht,hbig⟩ := hlarge x hxf
    have hb (a : ℕ) (ha : x ≤ a) (ha' : a ≤ x+H) : ‖∑ n∈Ioc y a,f x n‖ ≤ B := by
      have he := hgood x hxf y hyI hnot (a-y) (by omega)
      simpa only [Nat.add_sub_of_le (hyu.trans ha)] using he
    have he : (∑ n∈Ioc x (x+t),f x n)=(∑ n∈Ioc y (x+t),f x n)-(∑ n∈Ioc y x,f x n) := by
      rw [←sum_Ioc_consecutive (f x) hyu (Nat.le_add_right x t)]; abel
    rw [he] at hbig
    have hh := (norm_sub_le ..).trans (add_le_add (hb (x+t) (Nat.le_add_right ..) (Nat.add_le_add_left ht _))
      (hb x le_rfl (Nat.le_add_right ..)))
    linarith only [hh,hbig]
  have hdis : (↑G : Set ℕ).PairwiseDisjoint cell := by
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hz
    obtain ⟨hl',hu'⟩ := mem_Ioc.mp hz'
    rcases lt_or_gt_of_ne hne with h | h
    · have he := hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 h; omega
    · have he := hs y (mem_filter.mp hy).1 x (mem_filter.mp hx).1 h; omega
  have hcells : (G.biUnion cell).card=G.card*H := by
    rw [card_biUnion hdis]
    calc _ = ∑ _x∈G,H := sum_congr rfl (fun x hx => by
            change (Ioc (x-H) x).card=H
            rw [Nat.card_Ioc]; have := (mem_filter.mp hx).2; omega)
         _ = _ := by simp
  calc _ ≤ H*G.card := Nat.mul_le_mul_left _ hcnt
       _ = (G.biUnion cell).card := by rw [hcells,Nat.mul_comm]
       _ ≤ _ := card_le_card hsub

/-- A dyadic bilinear convolution with the product restricted to the translated window. -/
noncomputable def dyadicConvolution (α β : ℕ→ℂ) (M x t : ℕ) (z : ℂ) : ℂ :=
  ∑ a∈Ico M (2*M), α a*dividedSum β 0 x t a z

/-- Large bounded bilinear sums produce many dilation incidences with one shared frequency per divided grid cell. -/
theorem dyadic_incidences {X M L H : ℕ} (hM : 0 < M) (hL : 0 < L) (hML : H ≤ M*L)
    (E : Finset ℕ) (hE : E ⊆ Ico X (2*X)) (z : ℕ→ℂ) (hz : ∀ x∈E, ‖z x‖=1)
    (t : ℕ→ℕ) (ht : ∀ x∈E,t x ≤ H) (α β : ℕ→ℂ) {W η : ℝ} (hη : 0 < η) (hηW : η ≤ W)
    (hα : ∀ a∈Ico M (2*M), ‖α a‖ ≤ W) (hβ : ∀ n, ‖β n‖ ≤ W)
    (hsum : ∀ x∈E,2*W*η*(M:ℝ)*L ≤ ‖dyadicConvolution α β M x (t x) (z x)‖) :
    ∃ Y : Finset ℕ, Y.card ≤ 2*X/M/L+1 ∧ ∃ base : ℕ×ℕ→ℕ, ∃ v : ℕ→ℂ, ∃ S ⊆ E ×ˢ Ico M (2*M),
      η*(M:ℝ)*E.card ≤ (4896*(W/(η/2))^4)*W*S.card ∧ ∀ p∈S, base p∈Y ∧
        p.1 ≤ p.2*base p+2*M*L ∧ p.2*base p ≤ p.1 ∧ ‖(z p.1)^p.2-v (base p)‖ ≤ η/(32*W*L) := by
  let I := Ico M (2*M)
  let g := fun x a => dividedSum β 0 x (t x) a (z x)
  let A := fun x => I.filter (fun a => η*(L:ℝ) ≤ ‖g x a‖)
  let R := (E ×ˢ I).filter (fun p => p.2∈A p.1)
  have hW := hη.trans_le hηW
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have hi : I.card=M := by dsimp only [I]; rw [Nat.card_Ico]; omega
  have hsize (x : ℕ) (hx : x∈E) : η*(M:ℝ) ≤ (A x).card*W := by
    have haH (a : ℕ) (ha : a∈I) := (ht x hx).trans (hML.trans (Nat.mul_le_mul_right _ (mem_Ico.mp ha).1))
    have hlocal (a : ℕ) (ha : a∈I) : ‖g x a‖ ≤ (L:ℝ)*W := by
      have ha' := hM.trans_le (mem_Ico.mp ha).1
      have hlen := Nat.div_le_div_right (Nat.add_le_add_left (haH a ha) x) (c:=a)
      rw [Nat.add_mul_div_left _ _ ha'] at hlen
      let J := Ioc (max 0 (x/a)) ((x+t x)/a)
      have hJ : J.card ≤ L := by dsimp only [J]; rw [Nat.card_Ioc]; omega
      apply (norm_sum_le ..).trans
      calc _ ≤ ∑ _n∈J,W := sum_le_sum (fun n _ => by
              rw [norm_mul,norm_pow,norm_pow,hz x hx,one_pow,one_pow,mul_one]; exact hβ _)
           _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJ) hW.le
    have hrich : (∑ a∈A x,‖g x a‖) ≤ ((A x).card:ℝ)*((L:ℝ)*W) :=
      (sum_le_sum (s:=A x) (fun a ha => hlocal a (mem_filter.mp ha).1)).trans_eq (by rw [sum_const,nsmul_eq_mul])
    have hweak : (∑ a∈I \ A x,‖g x a‖) ≤ (M:ℝ)*(η*L) := calc
      _ ≤ ∑ _a∈I \ A x,η*(L:ℝ) := sum_le_sum (fun a ha => (lt_of_not_ge (fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h⟩))).le)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card sdiff_subset).trans_eq hi)) (by positivity)
    have hnorm : ‖dyadicConvolution α β M x (t x) (z x)‖ ≤ W*(∑ a∈I,‖g x a‖) := by
      apply (norm_sum_le ..).trans
      rw [mul_sum]
      exact sum_le_sum (fun a ha => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hα a ha) (norm_nonneg _))
    have he := sum_sdiff (f:=fun a => ‖g x a‖) (show A x ⊆ I from filter_subset ..)
    have hmass : 2*(η*(M:ℝ)*L) ≤ ∑ a∈I,‖g x a‖ := by
      apply le_of_mul_le_mul_left _ hW
      exact (le_of_eq (by ring : W*(2*(η*(M:ℝ)*L))=2*W*η*M*L)).trans ((hsum x hx).trans hnorm)
    apply le_of_mul_le_mul_right _ hl
    linarith only [hrich,hweak,he,hmass]
  have hRc : R.card=∑ x∈E,(A x).card := by
    apply (incidence_rows E I (fun x a => a∈A x)).trans
    apply sum_congr rfl
    intro x _
    apply congrArg card
    ext a; simp only [mem_filter,and_iff_right_iff_imp]; exact fun ha => (mem_filter.mp ha).1
  have hR : η*(M:ℝ)*E.card ≤ (R.card:ℝ)*W := calc
    _ = ∑ _x∈E,η*(M:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ x∈E,((A x).card:ℝ)*W := sum_le_sum hsize
    _ = _ := by rw [←sum_mul,hRc,Nat.cast_sum]
  let base := fun p : ℕ×ℕ => ((p.1/p.2)/L)*L
  let Y := (range (2*X/M/L+1)).image (fun j => j*L)
  have hwhere {p : ℕ×ℕ} (hp : p∈R) :
      p.1∈E ∧ p.2∈I ∧ base p∈Y ∧ p.1 ≤ p.2*base p+2*M*L ∧ p.2*base p ≤ p.1 := by
    obtain ⟨hes,ha⟩ := mem_filter.mp hp
    obtain ⟨hx,hm⟩ := mem_product.mp hes
    have hr := mem_Ico.mp hm
    have hamp := hM.trans_le hr.1
    have hcut := Nat.div_le_div_right ((Nat.div_le_div_right (mem_Ico.mp (hE hx)).2.le).trans (Nat.div_le_div_left hr.1 hM)) (c:=L)
    obtain ⟨hbase,hup⟩ := cell_geometry (x:=p.1) hamp hL
    change p.1 < p.2*(base p+L) at hup
    rw [Nat.mul_add] at hup
    exact ⟨hx,hm,mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hcut),rfl⟩,
      hup.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right L hr.2.le) _),hbase⟩
  have spec (y : ℕ) := divided_interval_cover (y:=y) hL β (show 0 < η/2 by linarith) (show η/2 ≤ W by linarith) (fun j _ => hβ _)
  let P := fun y => (spec y).choose
  let good := fun (p : ℕ×ℕ) (v : ℂ) => ‖(z p.1)^p.2-v‖ ≤ η/(32*W*L)
  have cover (p : ℕ×ℕ) (hp : p∈R) : ∃ v∈P (base p),good p v := by
    obtain ⟨hx,hm,_,_,_⟩ := hwhere hp
    have ha := hM.trans_le (mem_Ico.mp hm).1
    have hmod := Nat.mod_add_div (p.1/p.2) L
    have hlt := Nat.mod_lt (p.1/p.2) hL
    have hhi : p.1/p.2 < base p+L := by dsimp only [base]; rw [Nat.mul_comm _ L]; omega
    have hc := (spec (base p)).choose_spec.2.2 p.1 (t p.1) p.2 0 ha (Nat.div_mul_le_self ..) hhi
      ((ht p.1 hx).trans (hML.trans (Nat.mul_le_mul_right L (mem_Ico.mp hm).1))) (z p.1) (hz _ hx)
    have hstrong : η*(L:ℝ) ≤ ‖g p.1 p.2‖ := (mem_filter.mp (mem_filter.mp hp).2).2
    obtain ⟨v,hv,hv'⟩ := hc (by apply le_trans _ hstrong; exact le_of_eq (by push_cast; ring))
    exact ⟨v,hv,hv'.trans_eq (by push_cast; ring)⟩
  obtain ⟨v,_,hshare⟩ := shared_centers R base P good (fun y _ => (spec y).choose_spec.1) cover
  let S := R.filter (fun p => good p (v (base p)))
  refine ⟨Y,card_image_le.trans_eq (card_range _),base,v,S,(filter_subset ..).trans (filter_subset ..),?_,?_⟩
  · apply hR.trans
    exact (mul_le_mul_of_nonneg_right hshare hW.le).trans_eq (by ring)
  · intro p hp
    obtain ⟨hr,hg⟩ := mem_filter.mp hp
    obtain ⟨_,_,hy,hx,hb⟩ := hwhere hr
    exact ⟨hy,hx,hb,hg⟩

/-- Normalize the upper-cell recurrence at the original spatial and frequency scales. -/
private theorem normalized_profile {X H D L Z Q B : ℕ} (hX : 0 < X) (hH : 0 < H) (hL : 0 < L) (hQ : 0 < Q)
    (hgeom : 2*D < X*L) {l R : ℝ} (hl : 78337 ≤ l) (hR : 0 < R)
    (hQcap : (Q:ℝ) ≤ l^B) (hZ : (Z:ℝ) ≤ l*X*R)
    (hlo : R ≤ ((X:ℝ)/H)*L) (hup : (L:ℝ)*((X:ℝ)/H) ≤ l*R)
    (hLbig : 4*l^(B+3) ≤ L) (hHbig : 4*l^((5*(B+3)+1)+B) ≤ H)
    (E P : Finset ℕ) (hE : ∀ x∈E,X ≤ x) (hEc : (E.card:ℝ) ≤ 3*((X:ℝ)/H))
    (hP : R/l^B ≤ P.card) (z : ℕ→ℂ) (hz : ∀ x∈E,‖z x‖=1) {w : ℂ} (hw : ‖w‖=1)
    (hpaths : ∀ m∈P, ∃ x∈E, Z ≤ m*x+D ∧ m*x ≤ Z+D ∧ ‖w^m-(z x)^Q‖ ≤ l^B/H) :
    let e := B+3
    let p := 5*e+1
    let K := p+B+e+3
    ∃ u : ℕ, 0 < u ∧ (u:ℝ) ≤ l^K ∧ ∃ T : ℝ, |T| ≤ ((X:ℝ)/H)^2*l^K ∧
      ∃ F ⊆ E, (X:ℝ)/H ≤ l^(B+1)*F.card ∧ ∀ x∈F,
        ‖(z x)^u-Complex.exp (Complex.I*((T/(x:ℝ):ℝ):ℂ))‖ ≤ l^K/H := by
  let e := B+3
  let p := 5*e+1
  let K := p+B+e+3
  let N := (X:ℝ)/H
  let δ := 1/l^e
  let ε := l^B/H
  dsimp only
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have hLength : 0 < (L:ℝ) := by exact_mod_cast hL
  have hn : 0 < N := div_pos hx hh
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ ≤ 1 := (div_le_one (pow_pos hlp _)).mpr (one_le_pow₀ hl1)
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hscale := pow_le_pow_right₀ hl1 (by dsimp only [e]; omega : 1 ≤ e)
  rw [pow_one] at hscale
  have hbound : (recurrenceSize (δ/2):ℝ) ≤ l^p := calc
    _ = (recurrenceSize (1/(2*l^e)):ℝ) := by congr 2; dsimp only [δ]; ring
    _ ≤ (2*l^e)^5 := recurrence_size_upper (by linarith)
    _ = 32*l^(5*e) := by rw [mul_pow,Nat.mul_comm 5 e,pow_mul]; norm_num
    _ ≤ l*l^(5*e) := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlp.le _)
    _ = l^p := by dsimp only [p]; rw [pow_succ,mul_comm]
  have hden : δ*(L:ℝ)*E.card ≤ P.card := by
    apply le_trans _ hP
    calc _ ≤ δ*L*(3*N) := mul_le_mul_of_nonneg_left hEc (by positivity)
         _ = 3*δ*((L:ℝ)*N) := by ring
         _ ≤ 3*δ*(l*R) := mul_le_mul_of_nonneg_left hup (by positivity)
         _ = (R/l^B)*(3/l^2) := by dsimp only [δ,e]; rw [pow_add]; field_simp
         _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (sq_pos_of_pos hlp)).mpr (by nlinarith only [hl,sq_nonneg (l-1)]))
  have hlen : 4 ≤ δ*(L:ℝ) := by
    change 4 ≤ 1/l^e*(L:ℝ)
    rw [one_div,inv_mul_eq_div]
    exact (le_div_iff₀ (pow_pos hlp _)).mpr hLbig
  have hsmall : (recurrenceSize (δ/2):ℝ)*(2*ε) ≤ 1/2 := calc
    _ ≤ l^p*(2*ε) := mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = (2*l^(p+B))/(H:ℝ) := by dsimp only [ε]; rw [pow_add]; ring
    _ ≤ _ := (div_le_iff₀ hh).mpr (by change 4*l^(p+B) ≤ (H:ℝ) at hHbig; linarith only [hHbig])
  have hpne : P.Nonempty := card_pos.mp (by exact_mod_cast (div_pos hR (pow_pos hlp B)).trans_le hP)
  obtain ⟨q,hq,hql,T,hT,F,hF,hcover,hphase⟩ := paths_to_profile hX hL hgeom E P hE hpne z hz hw hδ hδ1 hε hden hlen hsmall hpaths
  have hqp : (q:ℝ) ≤ l^p := (Nat.cast_le.mpr hql.le).trans hbound
  have hu : ((Q*q:ℕ):ℝ) ≤ l^K := calc
    _ ≤ l^B*l^p := by rw [Nat.cast_mul]; exact mul_le_mul hQcap hqp (Nat.cast_nonneg _) (pow_nonneg hlp.le _)
    _ = l^(B+p) := (pow_add ..).symm
    _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega)
  have hfrac : 32*(q:ℝ)*ε/(δ*L) ≤ 32*l^p*ε/(δ*L) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqp (by norm_num)) hε) (by positivity)
  have hcoef : 32*l^(1+p+B+e) ≤ l^K := calc
    _ ≤ l*l^(1+p+B+e) := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlp.le _)
    _ = l^(1+p+B+e+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega)
  have hheight : |T| ≤ N^2*l^K := hT.trans (calc
    _ ≤ (l*X*(N*L))*(32*l^p*ε/(δ*L)) := mul_le_mul (hZ.trans (mul_le_mul_of_nonneg_left hlo (by positivity))) hfrac (by positivity) (by positivity)
    _ = N^2*(32*l^(1+p+B+e)) := by dsimp only [δ,ε,N]; simp only [pow_add,pow_one]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hcoef (sq_nonneg N))
  have hFnum : N ≤ l^(B+1)*F.card := by
    have hcov : (P.card:ℝ) ≤ (L:ℝ)*F.card := by exact_mod_cast hcover
    have hc := (div_le_iff₀ (pow_pos hlp B)).mp (hP.trans hcov)
    apply le_of_mul_le_mul_right _ hR
    calc _ ≤ N*((L:ℝ)*F.card*l^B) := mul_le_mul_of_nonneg_left hc hn.le
         _ = ((L:ℝ)*N)*(F.card*l^B) := by ring
         _ ≤ (l*R)*(F.card*l^B) := mul_le_mul_of_nonneg_right hup (by positivity)
         _ = _ := by rw [pow_succ]; ring
  have hDX : (D:ℝ)/X ≤ L := (div_le_iff₀ hx).mpr (by exact_mod_cast (show D ≤ L*X by rw [Nat.mul_comm L X]; omega))
  refine ⟨Q*q,Nat.mul_pos hQ hq,hu,T,hheight,F,hF,hFnum,?_⟩
  intro x hxF
  apply (hphase x hxF).trans
  calc _ ≤ l^p*ε+(L:ℝ)*(32*l^p*ε/(δ*L)) := add_le_add (mul_le_mul_of_nonneg_right hqp hε) (mul_le_mul hDX hfrac (by positivity) hLength.le)
       _ = (l^p*ε)*(1+32*l^e) := by dsimp only [δ]; field_simp
       _ ≤ (l^p*ε)*(l^e*l) := mul_le_mul_of_nonneg_left (by
          have he1 : 1 ≤ l^e := one_le_pow₀ hl1
          linarith only [he1,mul_le_mul_of_nonneg_right (show (33:ℝ) ≤ l by linarith) (pow_nonneg hlp.le e)]) (by positivity)
       _ = l^(p+B+e+1)/H := by dsimp only [ε]; simp only [pow_add,pow_one]; ring
       _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_right₀ hl1 (by dsimp only [K]; omega : p+B+e+1 ≤ K)) hh.le

private theorem cell_parameters {X H R D : ℕ} (hX : 0 < X) (hH : 0 < H) (hR : X ≤ R)
    {C l : ℝ} (hC : 1 ≤ C) (hD : (D:ℝ)=C*R*H) (hl : 2*C+1 ≤ l) :
    ∃ L : ℕ, 0 < L ∧ 2*D < X*L ∧ (H:ℝ) ≤ L ∧ (R:ℝ) ≤ ((X:ℝ)/H)*L ∧
      (L:ℝ)*((X:ℝ)/H) ≤ l*R := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have hH1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hX1 : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hRX : (X:ℝ) ≤ R := by exact_mod_cast hR
  let L := ⌊2*(D:ℝ)/X⌋₊+1
  have hfloor : 2*(D:ℝ)/X < (L:ℝ) := by simpa only [L,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (2*(D:ℝ)/X)
  have hc : 2*(D:ℝ) < (L:ℝ)*X := (div_lt_iff₀ hx).mp hfloor
  have hdRH : (R:ℝ)*H ≤ 2*D := by rw [hD]; linarith only [mul_le_mul_of_nonneg_right hC (mul_nonneg (Nat.cast_nonneg R) hh.le),mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) hh.le]
  have htop : (L:ℝ) ≤ 2*(D:ℝ)/X+1 := by
    dsimp only [L]; push_cast; exact add_le_add (Nat.floor_le (by positivity : 0 ≤ 2*(D:ℝ)/X)) le_rfl
  have hN : (X:ℝ)/H ≤ R := (div_le_self hx.le hH1).trans hRX
  refine ⟨L,Nat.zero_lt_succ _,by exact_mod_cast hc.trans_eq (mul_comm ..),?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hx
    calc (H:ℝ)*X ≤ (H:ℝ)*R := mul_le_mul_of_nonneg_left hRX hh.le
         _ = (R:ℝ)*H := mul_comm ..
         _ ≤ _ := hdRH.trans hc.le
  · rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hh).mpr (hdRH.trans (hc.le.trans_eq (mul_comm ..)))
  · calc _ ≤ (2*(D:ℝ)/X+1)*((X:ℝ)/H) := mul_le_mul_of_nonneg_right htop (div_nonneg hx.le hh.le)
         _ = 2*C*R+(X:ℝ)/H := by rw [hD]; field_simp
         _ ≤ (2*C+1)*R := by linarith only [hN]
         _ ≤ _ := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg R)

/-- At a fixed power-sized factor scale below the window, repeated dilation forces a common logarithmic derivative on a dense subfamily. -/
theorem seed_inverse_coordinates (A : ℕ) : ∃ K : ℕ, ∀ᶠ X : ℕ in Filter.atTop,
    ∀ H M : ℕ, (X:ℝ)^(17/36:ℝ) ≤ H → H ≤ X → (X:ℝ)^(1/200:ℝ) ≤ M → (M:ℝ) ≤ (X:ℝ)^(4/9:ℝ) →
    ∀ E ⊆ Ico X (2*X), Separated (4*H) E → ∀ z : ℕ→ℂ, (∀ x,‖z x‖=1) →
    ScaleSeed M (4*H) (X/H+1) 4 (A+1) E z ((M:ℝ)/H) →
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (Real.log X)^K ∧ ∃ T : ℝ, |T| ≤ ((X:ℝ)/H)^2*(Real.log X)^K ∧
      ∃ F ⊆ E, (X:ℝ)/H ≤ (Real.log X)^K*F.card ∧ ∀ x∈F,
        ‖(z x)^q-Complex.exp (Complex.I*((T/(x:ℝ):ℝ):ℂ))‖ ≤ (Real.log X)^K/H := by
  let r := 200
  obtain ⟨B,hrep⟩ := iterated_links r (A+1) 100 (by decide)
  let e := B+3
  let p := 5*e+1
  let K := p+B+e+3
  let C := ((r:ℝ)+1)*8^r*4
  let C' := 32*(16:ℝ)^r
  let Filt := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨M₀,hrep⟩ := Filter.eventually_atTop.mp hrep
  have hlg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨M₁,hMlog⟩ := Filter.eventually_atTop.mp (hlg.eventually_ge_atTop 4)
  let M₂ := max M₀ M₁
  have hpower := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/200)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨K,?_⟩
  filter_upwards [hpower.eventually_ge_atTop (max 2 (M₂:ℝ)),hlg.eventually_ge_atTop (max 78337 (max (2*C+1) C')),
    Filt.eventually (ThinBoundary.eventual_log_power e (17/36) 4 (by norm_num)),
    Filt.eventually (ThinBoundary.eventual_log_power (p+B) (17/36) 4 (by norm_num)),
    Filter.eventually_ge_atTop (2:ℕ)] with X hthreshold hlog hLbig hHlarge hX
  intro H M hHlo hHX hMlo hMhi E hE hsep z hz seed
  let N := X/H+1
  let R := M^r
  let D := (r+1)*(8*M)^r*(4*H)
  let l := Real.log (X:ℝ)
  have hl : 78337 ≤ l := le_of_max_le_left hlog
  have hlC : 2*C+1 ≤ l := le_of_max_le_left (le_of_max_le_right hlog)
  have hlC' : C' ≤ l := le_of_max_le_right (le_of_max_le_right hlog)
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hx : 0 < X := by omega
  have hxr : 0 < (X:ℝ) := by exact_mod_cast hx
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hhr := (Real.rpow_pos_of_pos hxr _).trans_le hHlo
  have hh : 0 < H := by exact_mod_cast hhr
  have hmf : 2 ≤ (X:ℝ)^(1/200:ℝ) := le_of_max_le_left hthreshold
  have hmp : 0 < (M:ℝ) := (Real.rpow_pos_of_pos hxr _).trans_le hMlo
  have hm : 0 < M := by exact_mod_cast hmp
  have hmx : (M:ℝ) ≤ X := hMhi.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (4/9:ℝ) ≤ 1))
  have hM₂ : M₂ ≤ M := by exact_mod_cast ((le_of_max_le_right hthreshold).trans hMlo : (M₂:ℝ) ≤ M)
  have hm4 : 4 ≤ Real.log (M:ℝ) := hMlog M (le_of_max_le_right hM₂)
  have hml : Real.log (M:ℝ) ≤ l := Real.log_le_log hmp hmx
  have hBpow := pow_le_pow_left₀ (Real.log_natCast_nonneg M) hml B
  have hN : (N:ℝ) ≤ 2*((X:ℝ)/H) := by
    have hratio : 1 ≤ (X:ℝ)/H := (one_le_div hhr).mpr (Nat.cast_le.mpr hHX)
    dsimp only [N]; push_cast
    linarith only [Nat.cast_div_le (α:=ℝ) (m:=X) (n:=H),hratio]
  have hcoverX : X ≤ N*H := by
    have h := Nat.mod_add_div X H
    have hc := Nat.mod_lt X hh
    dsimp only [N]; rw [Nat.add_mul,Nat.mul_comm (X/H) H,one_mul]; omega
  have hspan (x : ℕ) (hx : x∈E) : x ≤ N*4*(4*H) := by
    have he := (mem_Ico.mp (hE hx)).2
    nlinarith only [hcoverX,he,Nat.zero_le (N*H)]
  have hcard : (E.card:ℝ) ≤ 3*((X:ℝ)/H) := by
    have hc := separated_diameter (k:=N) (by omega : 0 < 4*H) hsep (fun s hs x hx => by
      have h₁ := (mem_Ico.mp (hE hs)).1
      have h₂ := (mem_Ico.mp (hE hx)).2
      nlinarith only [hcoverX,h₁,h₂,Nat.zero_le (N*H)])
    have hc' : (E.card:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast hc
    linarith only [hc',hN,(one_le_div hhr).mpr (Nat.cast_le.mpr hHX)]
  have hsmall : 2*((M:ℝ)/H) ≤ 1/((M:ℝ)^(1/(100:ℝ)))^2 := by
    have hs := Real.rpow_le_rpow hmp.le hmx (by norm_num : (0:ℝ) ≤ 1/100)
    have hprod : 2*(M:ℝ)*((M:ℝ)^(1/(100:ℝ)))^2 ≤ (H:ℝ) := calc
      _ ≤ ((X:ℝ)^(1/200:ℝ)*(X:ℝ)^(4/9:ℝ))*((X:ℝ)^(1/100:ℝ))^2 :=
        mul_le_mul (mul_le_mul hmf hMhi hmp.le (by positivity)) (pow_le_pow_left₀ (by positivity) hs _) (sq_nonneg _) (by positivity)
      _ = (X:ℝ)^((1/200:ℝ)+4/9+(1/100:ℝ)*2) := by rw [Real.rpow_add hxr,Real.rpow_add hxr,Real.rpow_mul hxr.le]; norm_num
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/200:ℝ)+4/9+(1/100:ℝ)*2 ≤ 17/36)).trans hHlo
    rw [←mul_div_assoc]
    exact (div_le_div_iff₀ hhr (sq_pos_of_pos (Real.rpow_pos_of_pos hmp _))).mpr (by simpa only [one_mul] using hprod)
  have hG : (4:ℝ) ≤ (Real.log M)^(A+1) := hm4.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ Real.log (M:ℝ)) (by omega : 1 ≤ A+1))
  obtain ⟨Q,hQ,hQcap,Z,hZ,w,hw,S,_,hS,hpaths⟩ := hrep M (le_of_max_le_left hM₂) (4*H) N 4 (by omega) (Nat.zero_lt_succ _) (by decide)
    (by simpa using hG) E hsep hspan z hz ((M:ℝ)/H) (by positivity) (by simpa only [Nat.cast_ofNat] using hsmall) seed
  have hRsq : X ≤ R := by
    have h := pow_le_pow_left₀ (by positivity) hMlo r
    have he : ((X:ℝ)^(1/200:ℝ))^r=(X:ℝ) := by
      dsimp only [r]; rw [←Real.rpow_natCast,←Real.rpow_mul hxr.le]; norm_num
    rw [he] at h; exact_mod_cast h
  have hR : 0 < (R:ℝ) := by exact_mod_cast pow_pos hm r
  have hDe : (D:ℝ)=C*R*H := by dsimp only [D,C,R]; push_cast; rw [mul_pow]; ring
  have hC : 1 ≤ C := by
    have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n:=r)
    dsimp only [C]; nlinarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (pow_nonneg (by norm_num : (0:ℝ) ≤ 8) r)]
  obtain ⟨L,hL,hgeom,hLX,hlo,hup⟩ := cell_parameters hx hh hRsq hC hDe hlC
  have hZbound : (Z:ℝ) ≤ l*X*R := by
    have he : (Z:ℝ) ≤ (N:ℝ)*4*((16:ℝ)*M)^r*(4*H) := by exact_mod_cast hZ
    apply he.trans
    calc _ ≤ (2*((X:ℝ)/H))*4*((16:ℝ)*M)^r*(4*H) := by gcongr
         _ = C'*X*R := by dsimp only [C',R]; push_cast; rw [mul_pow]; field_simp; norm_num
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlC' hxr.le) hR.le
  have hSsize : (R:ℝ)/l^B ≤ S.card := (div_le_div_of_nonneg_left hR.le (pow_pos (by linarith : 0 < Real.log (M:ℝ)) B) hBpow).trans (by simpa only [R,Nat.cast_pow] using hS)
  have hb (m : ℕ) (hm : m∈S) : ∃ x∈E, Z ≤ m*x+D ∧ m*x ≤ Z+D ∧ ‖w^m-(z x)^Q‖ ≤ l^B/H := by
    obtain ⟨x,hx,h₁,h₂,hφ⟩ := hpaths m hm
    refine ⟨x,hx,h₁,h₂,hφ.trans ?_⟩
    calc _ = (Real.log M)^B/H := by field_simp
         _ ≤ _ := div_le_div_of_nonneg_right hBpow hhr.le
  obtain ⟨q,hq,hql,T,hT,F,hFE,hcount,hphase⟩ := normalized_profile hx hh hL hQ hgeom hl hR (hQcap.trans hBpow) hZbound hlo hup
    ((hLbig.trans hHlo).trans hLX) (hHlarge.trans hHlo)
    E S (fun x hx => (mem_Ico.mp (hE hx)).1) hcard hSsize z (fun x _ => hz x) hw hb
  exact ⟨q,hq,hql,T,hT,F,hFE,hcount.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl1 (by dsimp only [K,p,e]; omega : B+1 ≤ K)) (Nat.cast_nonneg _)),hphase⟩

private theorem bounded_dyadic_seed {X H M A B : ℕ} (hH : 0 < H) (hM : 0 < M) (hMH : M ≤ H) (hHX : H ≤ X)
    {l : ℝ} (hl : 160000 ≤ l) (hlM : l ≤ (Real.log M)^2) (hlog : 1 ≤ Real.log M)
    (E : Finset ℕ) (hE : E ⊆ Ico X (2*X)) (hEc : ((X:ℝ)/H)/l^A ≤ E.card) (z : ℕ→ℂ) (hz : ∀ x∈E, ‖z x‖=1)
    (t : ℕ→ℕ) (ht : ∀ x∈E,t x ≤ H) (α β : ℕ→ℂ) (hα : ∀ a∈Ico M (2*M),‖α a‖ ≤ l^B) (hβ : ∀ n,‖β n‖ ≤ l^B)
    (hsum : ∀ x∈E,(H:ℝ)/l^A ≤ ‖dyadicConvolution α β M x (t x) (z x)‖) :
    let e := A+B+2
    let k := A+5*B+5*e+1
    ScaleSeed M (4*H) (X/H+1) 4 (2*k+1) E z ((M:ℝ)/H) := by
  let e := A+B+2
  let k := A+5*B+5*e+1
  let W := l^B
  let η := 1/l^e
  let N := X/H+1
  let L := H/M+1
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hL : 0 < L := Nat.zero_lt_succ _
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  have hx : 0 < (X:ℝ) := by exact_mod_cast hH.trans_le hHX
  have hML : H ≤ M*L := by
    have h := Nat.mod_add_div H M
    have h' := Nat.mod_lt H hM
    dsimp only [L]; rw [Nat.mul_add,Nat.mul_one]; omega
  have hMLu : M*L ≤ 2*H := by
    have h := Nat.mul_div_le H M
    dsimp only [L]; rw [Nat.mul_add,Nat.mul_one]; omega
  have hW : 0 < W := pow_pos hlp _
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηW : η ≤ W := ((div_le_one (pow_pos hlp _)).mpr (one_le_pow₀ hl1)).trans (one_le_pow₀ hl1)
  have hlarge (x : ℕ) (hx : x∈E) : 2*W*η*(M:ℝ)*L ≤ ‖dyadicConvolution α β M x (t x) (z x)‖ := by
    apply le_trans _ (hsum x hx)
    calc _ = (2*W*η)*((M:ℝ)*L) := by ring
         _ ≤ (2*W*η)*(2*(H:ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hMLu) (by positivity)
         _ = ((H:ℝ)/l^A)*(4/l^2) := by dsimp only [W,η,e]; rw [pow_add l (A+B) 2,pow_add l A B]; field_simp; norm_num
         _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (sq_pos_of_pos hlp)).mpr (by nlinarith only [hl,sq_nonneg (l-1)]))
  obtain ⟨Y,hY,base,v,S,hS,hsize,hlinks⟩ := dyadic_incidences hM hL hML E hE z hz t ht α β hη hηW hα hβ hlarge
  have hYcap : Y.card ≤ N*4 := by
    apply hY.trans
    rw [Nat.div_div_eq_div_mul]
    have ht : (2*X)/(M*L) ≤ (2*X)/H := Nat.div_le_div_left hML hH
    have hR : (2*X)/H < 2*N := (Nat.div_lt_iff_lt_mul hH).mpr (by
      have h := Nat.mod_add_div X H
      have hr := Nat.mod_lt X hH
      have he : X < N*H := by dsimp only [N]; rw [Nat.add_mul,Nat.mul_comm (X/H) H,one_mul]; omega
      nlinarith only [he])
    omega
  have hNup : (N:ℝ) ≤ 2*((X:ℝ)/H) := by
    dsimp only [N]; push_cast; linarith only [Nat.cast_div_le (α:=ℝ) (m:=X) (n:=H),(one_le_div hh).mpr (Nat.cast_le.mpr hHX)]
  have hNrows : (N:ℝ) ≤ 2*(E.card:ℝ)*l^A := hNup.trans (by
    have h := (div_le_iff₀ (pow_pos hlp A)).mp hEc
    linarith only [h])
  let c₀ := 4896*(W/(η/2))^4
  have hmass : (N:ℝ)*M ≤ (S.card:ℝ)*l^k := calc
    _ ≤ (2*(E.card:ℝ)*l^A)*M := mul_le_mul_of_nonneg_right hNrows hm.le
    _ = (2*l^A/η)*(η*M*E.card) := by field_simp
    _ ≤ (2*l^A/η)*(c₀*W*S.card) := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = (S.card:ℝ)*((156672:ℝ)*l^(A+5*B+5*e)) := by
        dsimp only [c₀,W,η]
        rw [pow_add l (A+5*B) (5*e),pow_add l A (5*B),Nat.mul_comm 5 B,Nat.mul_comm 5 e,pow_mul l B 5,pow_mul l e 5]
        field_simp; ring
    _ ≤ _ := by dsimp only [k]; rw [pow_succ]; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _); linarith only [mul_le_mul_of_nonneg_right (show 156672 ≤ l by linarith) (pow_nonneg hlp.le (A+5*B+5*e))]
  have hmden : l^k ≤ (Real.log M)^(2*k+1) := calc
    _ ≤ ((Real.log M)^2)^k := pow_le_pow_left₀ hlp.le hlM k
    _ = (Real.log M)^(2*k) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_right₀ hlog (by omega)
  dsimp only
  refine ⟨Y,hYcap,S,hS,(div_le_iff₀ (pow_pos (by linarith : 0 < Real.log M) _)).mpr (hmass.trans (mul_le_mul_of_nonneg_left hmden (Nat.cast_nonneg _))),
    base,fun p hp => (hlinks p hp).1,v,?_⟩
  intro p hp
  obtain ⟨_,h₁,h₂,hφ⟩ := hlinks p hp
  refine ⟨h₁.trans (Nat.add_le_add_left (by nlinarith only [hMLu] : 2*M*L ≤ 4*H) _),h₂.trans (Nat.le_add_right ..),hφ.trans ?_⟩
  have hden : 1/(L:ℝ) ≤ (M:ℝ)/H := (div_le_div_iff₀ hLr hh).mpr (by simpa only [one_mul] using (show (H:ℝ) ≤ M*L by exact_mod_cast hML))
  apply le_trans _ hden
  apply (div_le_div_iff₀ (by positivity : 0 < 32*W*L) hLr).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hηW hLr.le,mul_nonneg hW.le hLr.le]

/-- Large dyadic convolutions with bounded coefficients force a single inverse-coordinate phase on many starts. -/
theorem bounded_dyadic_inverse (A B : ℕ) : ∃ K : ℕ, ∀ᶠ X : ℕ in Filter.atTop,
    ∀ H M : ℕ, (X:ℝ)^(17/36:ℝ) ≤ H → H ≤ X → (X:ℝ)^(1/200:ℝ) ≤ M → (M:ℝ) ≤ (X:ℝ)^(4/9:ℝ) →
    ∀ E ⊆ Ico X (2*X), Separated (4*H) E → ((X:ℝ)/H)/(Real.log X)^A ≤ E.card →
    ∀ z : ℕ→ℂ, (∀ x,‖z x‖=1) → ∀ t : ℕ→ℕ, (∀ x∈E,t x ≤ H) → ∀ α β : ℕ→ℂ,
    (∀ a∈Ico M (2*M),‖α a‖ ≤ (Real.log X)^B) → (∀ n, ‖β n‖ ≤ (Real.log X)^B) →
    (∀ x∈E,(H:ℝ)/(Real.log X)^A ≤ ‖dyadicConvolution α β M x (t x) (z x)‖) →
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (Real.log X)^K ∧ ∃ T : ℝ, |T| ≤ ((X:ℝ)/H)^2*(Real.log X)^K ∧
      ∃ F ⊆ E, (X:ℝ)/H ≤ (Real.log X)^K*F.card ∧ ∀ x∈F,
        ‖(z x)^q-Complex.exp (Complex.I*((T/(x:ℝ):ℝ):ℂ))‖ ≤ (Real.log X)^K/H := by
  let e := A+B+2
  let k := A+5*B+5*e+1
  obtain ⟨K,hprofile⟩ := seed_inverse_coordinates (2*k)
  refine ⟨K,?_⟩
  filter_upwards [hprofile,(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 160000,
    Filter.eventually_ge_atTop (2:ℕ)] with X hprofile hlog hX
  intro H M hlo hHX hMlo hMhi E hE hsep hnum z hz t ht α β hα hβ hhit
  let l := Real.log (X:ℝ)
  change 160000 ≤ l at hlog
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx : 0 < (X:ℝ) := by linarith
  have hmpos := (Real.rpow_pos_of_pos hx _).trans_le hMlo
  have hm : 0 < M := by exact_mod_cast hmpos
  have hh : 0 < H := by exact_mod_cast (Real.rpow_pos_of_pos hx _).trans_le hlo
  have hMH : M ≤ H := by exact_mod_cast hMhi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (4/9:ℝ) ≤ 17/36)).trans hlo)
  have hlow := Real.log_le_log (Real.rpow_pos_of_pos hx _) hMlo
  rw [Real.log_rpow hx] at hlow
  change (1/200:ℝ)*l ≤ Real.log M at hlow
  have hm200 : 200 ≤ Real.log (M:ℝ) := by linarith
  have hlM : l ≤ (Real.log M)^2 := by nlinarith only [hlow,mul_le_mul_of_nonneg_right hm200 (Real.log_natCast_nonneg M)]
  exact hprofile H M hlo hHX hMlo hMhi E hE hsep z hz
    (bounded_dyadic_seed hh hm hMH hHX hlog hlM (by linarith) E hE hnum z (fun x _ => hz x) t ht α β hα hβ hhit)

private theorem divided_reindex (β : ℕ→ℂ) {a : ℕ} (ha : 0 < a) (x t : ℕ) (z : ℂ) :
    (∑ n∈(Ioc x (x+t)).filter (fun m => a ∣ m),β (n/a)*z^n)=dividedSum β 0 x t a z := by
  let : NeZero a := ⟨ha.ne'⟩
  have hfilter : (Ioc x (x+t)).filter (fun m => a ∣ m)=(Ioc x (x+t)).filter (fun m : ℕ => (m:ZMod a)=0) :=
    filter_congr (fun m _ => (ZMod.natCast_eq_zero_iff m a).symm)
  have hdiv := Nat.div_le_div_right (Nat.le_add_right x t) (c:=a)
  have hset : Ico (RationalArcs.apStart a 0 x) (RationalArcs.apStart a 0 x+RationalArcs.apLength a 0 x t)=Ioc (x/a) ((x+t)/a) := by
    ext j; simp only [RationalArcs.apStart,RationalArcs.apLength,Nat.sub_zero,mem_Ico,mem_Ioc]; omega
  rw [hfilter,RationalArcs.progression_sum (0:ZMod a) (by simp),ZMod.val_zero,hset,dividedSum,Nat.zero_max]
  apply sum_congr rfl
  intro j _
  rw [Nat.zero_add,Nat.mul_div_cancel_left _ ha,pow_mul]

/-- Partition the first factor of an interval convolution into complete dyadic blocks. -/
theorem dyadic_expansion (α β : ArithmeticFunction ℝ) (D x t : ℕ) (z : ℂ) (hα : ∀ n > D,α n=0) :
    intervalSum (α*β) x t z=∑ j∈range (Nat.log 2 D+1),
      dyadicConvolution (fun n => (α n:ℂ)) (fun n => (β n:ℂ)) (2^j) x t z := by
  let I := Ioc 0 D
  let J := range (Nat.log 2 D+1)
  let v := fun a : ℕ => (α a:ℂ)*dividedSum (fun n => (β n:ℂ)) 0 x t a z
  let block := fun j : ℕ => I.filter (fun a => Nat.log 2 a=j)
  have hv : intervalSum (α*β) x t z=∑ a∈I,v a := by
    rw [window_convolution α β D x t z hα]
    apply sum_congr rfl
    intro a ha
    exact congrArg (fun u => (α a:ℂ)*u) (divided_reindex (fun n => (β n:ℂ)) (mem_Ioc.mp ha).1 x t z)
  have hmap (a : ℕ) (ha : a∈I) : Nat.log 2 a∈J := mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Ioc.mp ha).2))
  rw [hv,←sum_fiberwise_of_maps_to hmap v]
  apply sum_congr rfl
  intro j hj
  change (∑ a∈block j,v a)=∑ a∈Ico (2^j) (2*2^j),v a
  have heq : (2:ℕ)^(j+1)=2*2^j := by rw [pow_succ,Nat.mul_comm]
  apply sum_subset_zero_on_sdiff
  · intro a ha
    obtain ⟨hI,he⟩ := mem_filter.mp ha
    rw [←heq,←he]
    exact mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (mem_Ioc.mp hI).1.ne',Nat.lt_pow_succ_log_self (by norm_num) _⟩
  · intro a ha
    obtain ⟨hslot,hex⟩ := mem_sdiff.mp ha
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hslot
    have hp := (pow_pos (by decide : 0 < (2:ℕ)) j).trans_le hlo
    have h := Nat.log_eq_of_pow_le_of_lt_pow hlo (heq ▸ hhi)
    have hn : D < a := lt_of_not_ge (fun hD => hex (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,hD⟩,h⟩))
    simp only [v,hα a hn,Complex.ofReal_zero,zero_mul]
  · intro _ _; rfl

/-- One nonempty dyadic block carries the average share and certifies its factor scale. -/
theorem dyadic_witness (α β : ArithmeticFunction ℝ) {D x t : ℕ} {z : ℂ} (hα : ∀ n > D,α n=0)
    {u v lam : ℝ} (hlam : 0 < lam) (hs : ∀ n : ℕ, α n≠0 → u ≤ n ∧ (n:ℝ) ≤ v)
    (hlarge : lam ≤ ‖intervalSum (α*β) x t z‖) :
    ∃ j ≤ Nat.log 2 D, u ≤ 2*((2^j:ℕ):ℝ) ∧ ((2^j:ℕ):ℝ) ≤ v ∧ lam ≤ (Nat.log 2 D+1:ℕ)*
      ‖dyadicConvolution (fun n => (α n:ℂ)) (fun n => (β n:ℂ)) (2^j) x t z‖ := by
  let J := range (Nat.log 2 D+1)
  let f := fun j : ℕ => dyadicConvolution (fun n => (α n:ℂ)) (fun n => (β n:ℂ)) (2^j) x t z
  obtain ⟨j,hj,hmax⟩ := J.exists_max_image (fun j => ‖f j‖) ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  rw [dyadic_expansion α β D x t z hα] at hlarge
  have hhi : lam ≤ (Nat.log 2 D+1:ℕ)*‖f j‖ := hlarge.trans ((norm_sum_le ..).trans (calc
    _ ≤ ∑ _u∈J,‖f j‖ := sum_le_sum (fun i hi => hmax i hi)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]))
  have he : ∃ a∈Ico (2^j) (2*2^j),α a≠0 := by
    by_contra! hf
    have hz : f j=0 := sum_eq_zero (fun a ha => by change (α a:ℂ)*_=0; rw [hf a ha,Complex.ofReal_zero,zero_mul])
    rw [hz,norm_zero,mul_zero] at hhi; linarith
  obtain ⟨a,ha,hr⟩ := he
  obtain ⟨hl,hu⟩ := hs a hr
  exact ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),hl.trans (by exact_mod_cast (mem_Ico.mp ha).2.le),
    (Nat.cast_le.mpr (mem_Ico.mp ha).1).trans hu,hhi⟩

end Spectrum

end MinorArcs

namespace MovingArcs

private theorem round_distance (θ : ℝ) : 4*|θ-(round θ:ℝ)| ≤ ‖MinorArcs.phase θ-1‖ := by
  let d := θ-(round θ:ℝ)
  have he : MinorArcs.phase θ=MinorArcs.phase d := by
    calc _ = MinorArcs.phase (d+(round θ:ℝ)) := by dsimp only [d]; rw [sub_add_cancel]
         _ = _ := by rw [MinorArcs.phase_add,MinorArcs.phase_int,mul_one]
  have hd : |d|≤1/2 := abs_sub_round θ
  have hangle : |Real.pi*d|≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left hd Real.pi_pos.le).trans_eq (by ring)
  have hsin : 2*|d|≤|Real.sin (Real.pi*d)| := calc
    _ = 2/Real.pi*|Real.pi*d| := by rw [abs_mul,abs_of_pos Real.pi_pos]; field_simp
    _ ≤ _ := Real.mul_abs_le_abs_sin hangle
  rw [he,MinorArcs.phase,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2*Real.pi*d/2=Real.pi*d by ring,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) <2)]
  change 4*|d|≤ _; linarith only [hsin]

private theorem nearby_fraction {X H b J : ℕ} {T : ℝ} (hH : 0 < H)
    (h : MinorArcs.nearRational X H b J (MinorArcs.phase T)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (Real.log X)^b ∧ ∃ a : ℤ, |T-(a:ℝ)/q| ≤ (Real.log X)^J/H := by
  obtain ⟨q,hq,hqcap,w,hw,hper,hclose⟩ := h
  let a := round ((q:ℝ)*T)
  have hqp : 0 <(q:ℝ) := by exact_mod_cast hq
  have hHp : 0 <(H:ℝ) := by exact_mod_cast hH
  have hc := MinorArcs.Spectrum.unit_power (MinorArcs.norm_phase T) hw q
  rw [hper,←MinorArcs.phase_nat_mul] at hc
  have hr := (round_distance ((q:ℝ)*T)).trans hc
  have hsep : ‖MinorArcs.phase T-w‖ ≤ (Real.log X)^J/H := (le_div_iff₀ hHp).mpr (by linarith only [hclose])
  have hh := hr.trans (mul_le_mul_of_nonneg_left hsep hqp.le)
  refine ⟨q,hq,hqcap,a,?_⟩
  have habs : |T-(a:ℝ)/q|=|(q:ℝ)*T-a|/q := by
    have he : T-(a:ℝ)/q=((q:ℝ)*T-a)/q := by field_simp
    rw [he,abs_div,abs_of_pos hqp]
  rw [habs]
  apply (div_le_iff₀ hqp).mpr
  change 4*|(q:ℝ)*T-a|≤ _ at hh
  linarith only [hh,abs_nonneg ((q:ℝ)*T-a)]

private noncomputable def strip (X q : ℕ) (a : ℤ) (T ρ : ℝ) : Finset ℕ :=
  (Ico X (2*X)).filter (fun x => |T/x-(a:ℝ)/q|≤ρ)

private theorem strip_card {X q : ℕ} {a : ℤ} {T ρ : ℝ} (hX : 0 < X) (hT : 0 < |T|) (hρ : 0 ≤ρ) :
    ((strip X q a T ρ).card:ℝ) ≤ 8*(X:ℝ)^2*ρ/|T|+1 := by
  let S := strip X q a T ρ
  have hxp : 0 <(X:ℝ) := by exact_mod_cast hX
  by_cases hne : S.Nonempty
  · let s := S.min' hne
    obtain ⟨hsI,hsclose⟩ := mem_filter.mp (S.min'_mem hne)
    change |T/(s:ℝ)-(a:ℝ)/q|≤ρ at hsclose
    obtain ⟨hsx,hsX⟩ := mem_Ico.mp hsI
    have hspos : 0 <(s:ℝ) := by exact_mod_cast hX.trans_le hsx
    let D := ⌊8*(X:ℝ)^2*ρ/|T|⌋₊
    have hsub : S ⊆ Icc s (s+D) := by
      intro x hx
      have hsl : s ≤ x := S.min'_le x hx
      obtain ⟨hxI,hclose⟩ := mem_filter.mp hx
      obtain ⟨hxl,hxu⟩ := mem_Ico.mp hxI
      have hxpos : 0 <(x:ℝ) := by exact_mod_cast hX.trans_le hxl
      have hd : |T/(s:ℝ)-T/x|≤2*ρ := by linarith only [abs_sub_le (T/(s:ℝ)) ((a:ℝ)/q) (T/(x:ℝ)),hsclose,
        (abs_sub_comm ((a:ℝ)/q) (T/(x:ℝ))).le.trans hclose]
      have hprod : (s:ℝ)*x ≤4*(X:ℝ)^2 := (mul_le_mul (by exact_mod_cast hsX.le : (s:ℝ) ≤2*X)
        (by exact_mod_cast hxu.le : (x:ℝ) ≤2*X) hxpos.le (by positivity)).trans_eq (by ring)
      have hid : |T/(s:ℝ)-T/x| * ((s:ℝ)*x) = |T| * ((x:ℝ)-s) := by
        rw [←abs_of_nonneg (mul_nonneg hspos.le hxpos.le),←abs_mul,show (T/(s:ℝ)-T/x)*((s:ℝ)*x)=T*((x:ℝ)-s) by field_simp,
          abs_mul,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hsl))]
      have hfinal := mul_le_mul hd hprod (mul_nonneg hspos.le hxpos.le) (by positivity)
      rw [hid] at hfinal
      have hv : ((x-s:ℕ):ℝ) ≤ 8*(X:ℝ)^2*ρ/|T| := by
        rw [Nat.cast_sub hsl]
        apply (le_div_iff₀ hT).mpr
        linarith only [hfinal]
      exact mem_Icc.mpr ⟨hsl,by have h := Nat.le_floor hv; change x-s ≤ D at h; omega⟩
    have hcount := card_le_card hsub
    rw [Nat.card_Icc] at hcount
    have hc : S.card ≤ D+1 := by omega
    exact (Nat.cast_le.mpr hc).trans (by rw [Nat.cast_add,Nat.cast_one]; exact add_le_add_left (Nat.floor_le (by positivity)) _)
  · change (S.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]; positivity

/-- An explicit bound for the rational exceptional starts of an inverse-coordinate phase. -/
theorem rational_start_count {X H b J : ℕ} (hX : 0 < X) (hH : 0 < H) {T : ℝ} (hT : 0 < |T|)
    (hρ : (Real.log X)^J/H ≤1) :
    let l := Real.log (X:ℝ)
    let ρ := l^J/H
    let Q := l^b
    ((((Ico X (2*X)).filter (fun x : ℕ => MinorArcs.nearRational X H b J (MinorArcs.phase (T/(x:ℝ))))).card):ℝ) ≤
      Q*(2*Q*(|T|/X+1)+3)*(8*(X:ℝ)^2*ρ/|T|+1) := by
  let l := Real.log (X:ℝ)
  let ρ := l^J/H
  let Q := l^b
  let K := ⌈Q*(|T|/X+1)⌉₊
  let U := Icc 1 ⌊Q⌋₊
  let V := Icc (-(K:ℤ)) (K:ℤ)
  let B := (Ico X (2*X)).filter (fun x : ℕ => MinorArcs.nearRational X H b J (MinorArcs.phase (T/(x:ℝ))))
  let f := fun p : ℕ×ℤ => strip X p.1 p.2 T ρ
  have hl : 0 ≤ l := Real.log_natCast_nonneg X
  have hQ : 0 ≤ Q := pow_nonneg hl _
  have hρ0 : 0 ≤ρ := div_nonneg (pow_nonneg hl _) (Nat.cast_nonneg _)
  have hxp : 0 <(X:ℝ) := by exact_mod_cast hX
  have sub : B ⊆ (U ×ˢ V).biUnion f := by
    intro x hx
    obtain ⟨hi,hnear⟩ := mem_filter.mp hx
    obtain ⟨q,hq,hql,a,ha⟩ := nearby_fraction hH hnear
    have hxr := mem_Ico.mp hi
    have hxpos : 0 <(x:ℝ) := by exact_mod_cast hX.trans_le hxr.1
    have hqp : 0 <(q:ℝ) := by exact_mod_cast hq
    have ha' : |(a:ℝ)/q|≤|T|/X+1 := calc
      _ ≤ |T/(x:ℝ)|+|T/x-(a:ℝ)/q| := by
        have he := abs_add_le (T/(x:ℝ)) ((a:ℝ)/q-T/x)
        rw [show T/(x:ℝ)+((a:ℝ)/q-T/x)=(a:ℝ)/q by ring,abs_sub_comm ((a:ℝ)/q) (T/(x:ℝ))] at he
        exact he
      _ ≤ _ := by rw [abs_div,abs_of_pos hxpos]; exact add_le_add (div_le_div_of_nonneg_left hT.le hxp (Nat.cast_le.mpr hxr.1)) (ha.trans hρ)
    rw [abs_div,abs_of_pos hqp] at ha'
    have hc : |(a:ℝ)|≤(K:ℝ) := ((div_le_iff₀ hqp).mp ha').trans
      (((mul_le_mul_of_nonneg_left hql (by positivity : 0 ≤|T|/X+1)).trans_eq (by ring)).trans (Nat.le_ceil _))
    have haK : -(K:ℤ) ≤ a ∧ a ≤(K:ℤ) := by exact_mod_cast abs_le.mp hc
    exact mem_biUnion.mpr ⟨(q,a),mem_product.mpr ⟨mem_Icc.mpr ⟨hq,Nat.le_floor hql⟩,mem_Icc.mpr haK⟩,mem_filter.mpr ⟨hi,ha⟩⟩
  have hcard : (B.card:ℝ) ≤∑ p∈U ×ˢ V, ((f p).card:ℝ) := by exact_mod_cast (card_le_card sub).trans card_biUnion_le
  have hU : (U.card:ℝ) ≤ Q := by simpa [U] using Nat.floor_le hQ
  have hV : (V.card:ℝ) ≤2*Q*(|T|/X+1)+3 := by
    have hn : V.card=2*K+1 := by dsimp only [V]; rw [Int.card_Icc]; omega
    rw [hn]; push_cast
    have he := Nat.ceil_lt_add_one (mul_nonneg hQ (by positivity : 0 ≤|T|/X+1)); change (K:ℝ) < _ at he
    linarith only [he]
  change (B.card:ℝ) ≤ _
  calc _ ≤ _ := hcard
       _ ≤ ∑ _p∈U ×ˢ V,(8*(X:ℝ)^2*ρ/|T|+1) := sum_le_sum (fun p _ => strip_card hX hT hρ0)
       _ = ((U ×ˢ V).card:ℝ)*(8*(X:ℝ)^2*ρ/|T|+1) := by simp; ring
       _ ≤ _ := by rw [card_product,Nat.cast_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul hU hV (Nat.cast_nonneg _) hQ) (by positivity)

private theorem start_count_budget {X H D Q R t : ℝ} (hX : 1 ≤ X) (hH : 0 < H) (hD : 1 ≤ D)
    (hQ : 1 ≤ Q) (hR : 1 ≤ R) (ht : 0 < t) (hvol : 200*D*Q^2*R ≤ H)
    (hroot : 200*D*Q^2 ≤ Real.sqrt X) (hlo : 200*D*Q^2*R*X/H ≤ t) (hhi : t ≤ X*Real.sqrt X) :
    Q*(2*Q*(t/X+1)+3)*(8*X^2*(R/H)/t+1) ≤ X/D := by
  have hx : 0 < X := by linarith
  have hd : 0 < D := by linarith
  have hq : 0 < Q := by linarith
  have hr : 0 < R := by linarith
  let s := t/X
  let ρ := R/H
  have hs : 0 ≤ s := div_nonneg ht.le hx.le
  have hρ : 0 ≤ρ := div_nonneg hr.le hH.le
  have hα : D*Q^2*ρ ≤1/200 := calc
    _ = D*Q^2*R/H := by dsimp only [ρ]; ring
    _ ≤ _ := (div_le_iff₀ hH).mpr (by linarith only [hvol])
  have hβ : D*Q^2*X*ρ/t ≤1/200 := by
    apply (div_le_iff₀ ht).mpr
    have he : 200*D*Q^2*R*X/H=200*(D*Q^2*X*ρ) := by dsimp only [ρ]; ring
    rw [he] at hlo; linarith only [hlo]
  have hsqrt : Real.sqrt X ≤ X := by rw [Real.sqrt_le_iff]; exact ⟨hx.le,by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hX)]⟩
  have hslt : s ≤ Real.sqrt X := (div_le_iff₀ hx).mpr (by linarith only [hhi])
  have hγ : D*Q^2*s ≤ X/200 := by
    have he := mul_le_mul hroot hslt hs (Real.sqrt_nonneg X)
    rw [←sq,Real.sq_sqrt hx.le] at he
    linarith only [he]
  have hδ : D*Q^2 ≤ X/200 := by linarith only [hroot,hsqrt]
  have hcoef : Q*(2*Q*(s+1)+3) ≤ 5*Q^2*(s+1) := by
    have he := le_mul_of_one_le_right hq.le (one_le_mul_of_one_le_of_one_le hQ (by linarith : 1 ≤ s+1))
    nlinarith [mul_nonneg hq.le hs,mul_nonneg (sub_nonneg.mpr hQ) (add_nonneg hs zero_le_one)]
  apply (le_div_iff₀ hd).mpr
  change Q*(2*Q*(s+1)+3)*(8*X^2*ρ/t+1)*D ≤ X
  calc
    _ ≤ (5*Q^2*(s+1))*(8*X^2*ρ/t+1)*D := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) hd.le
    _ = 40*X*(D*Q^2*ρ)+40*X*(D*Q^2*X*ρ/t)+5*(D*Q^2*s)+5*(D*Q^2) := by
      dsimp only [s]; field_simp; ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hα hx.le,mul_le_mul_of_nonneg_left hβ hx.le,hγ,hδ,hx.le]

/-- At a fixed high logarithmic frequency, only logarithmically few origins have a rational local derivative. -/
theorem high_phase_exceptions (A b J : ℕ) : ∃ K : ℕ, ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ,
    (X:ℝ)^(1/3:ℝ) ≤ H → H ≤ X → ∀ T : ℝ, (X:ℝ)/H*(Real.log X)^K ≤|T| → |T|≤(X:ℝ)*Real.sqrt X →
      ((((Ico X (2*X)).filter (fun x : ℕ => MinorArcs.nearRational X H b J (MinorArcs.phase (T/(x:ℝ))))).card):ℝ) ≤ X/(Real.log X)^A := by
  let K := A+b*2+J+1
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  refine ⟨K,?_⟩
  filter_upwards [hn.eventually (ThinBoundary.eventual_log_power K (1/3) 1 (by norm_num)),
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 200,Filter.eventually_ge_atTop (2:ℕ)] with X hgrow hl hX
  intro H hmin _ T hlow hhigh
  let l := Real.log (X:ℝ)
  change 200 ≤ l at hl
  have hl1 : 1 ≤ l := by linarith
  have hlp : 0 < l := by linarith
  have hx : 0 <(X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hx1 : 1 ≤(X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hh : 0 <(H:ℝ) := (Real.rpow_pos_of_pos hx _).trans_le hmin
  have hH : 0 < H := by exact_mod_cast hh
  have hT : 0 < |T| := (mul_pos (div_pos hx hh) (pow_pos hlp K)).trans_le hlow
  have hcomp : 200*l^A*(l^b)^2*l^J ≤ l^K := calc
    _ = 200*(l^A*(l^b)^2*l^J) := by ring
    _ ≤ l*(l^A*(l^b)^2*l^J) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by dsimp only [K]; simp only [pow_add,pow_mul,pow_one]; ring
  have hg : l^K ≤ (X:ℝ)^(1/3:ℝ) := by simpa only [one_mul] using hgrow
  have hvol := hcomp.trans (hg.trans hmin)
  have hone : 1 ≤200*l^A*(l^b)^2 := by
    have h₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl1 (n:=A)) (one_le_pow₀ (one_le_pow₀ hl1 (n:=b)) (n:=2))
    linarith only [h₁]
  have hρ : l^J/(H:ℝ) ≤1 := (div_le_one hh).mpr ((le_mul_of_one_le_left (pow_nonneg hlp.le _) hone).trans hvol)
  apply (rational_start_count (b:=b) (J:=J) (by omega : 0 < X) hH hT hρ).trans
  apply start_count_budget hx1 hh (one_le_pow₀ hl1) (one_le_pow₀ hl1) (one_le_pow₀ hl1) hT hvol _ _ hhigh
  · apply (le_mul_of_one_le_right (by positivity : 0 ≤200*l^A*(l^b)^2) (one_le_pow₀ hl1 (n:=J))).trans
    rw [Real.sqrt_eq_rpow]
    exact hcomp.trans (hg.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcomp hx.le) hh.le).trans
      ((by ring : l^K*(X:ℝ)/H=(X:ℝ)/H*l^K).le.trans hlow)

end MovingArcs

namespace QuadraticWindow

open Finset
open scoped ComplexConjugate

private noncomputable def triangle (f : ℕ→ℂ) (L : ℕ) : ℂ :=
  ∑ i∈range L, f i*conj (∑ j∈range i,f j)

private theorem square_sum_identity (f : ℕ→ℂ) (L : ℕ) :
    (∑ i∈range L,f i)*conj (∑ i∈range L,f i) =
      (∑ i∈range L,f i*conj (f i))+triangle f L+conj (triangle f L) := by
  have hs (n : ℕ) : triangle f (n+1) = triangle f n+f n*conj (∑ j∈range n,f j) := sum_range_succ ..
  induction L with
  | zero => simp [triangle]
  | succ L ih =>
    simp only [sum_range_succ,hs,map_add,map_mul,starRingEnd_self_apply]
    linear_combination ih

private theorem triangle_by_shift (f : ℕ→ℂ) (L : ℕ) :
    triangle f L = ∑ h∈Ioc 0 L,∑ n∈range (L-h), f (n+h)*conj (f n) := by
  unfold triangle
  simp_rw [map_sum,mul_sum]
  rw [sum_sigma' (range L) range (fun i j => f i*conj (f j)),
    sum_sigma' (Ioc 0 L) (fun h => range (L-h)) (fun h n => f (n+h)*conj (f n))]
  refine sum_bij' (fun p _ => ⟨p.1-p.2,p.2⟩) (fun p _ => ⟨p.2+p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj⟩ := mem_sigma.mp hp
    have hi' : i< L := mem_range.mp hi
    have hj' : j< i := mem_range.mp hj
    apply mem_sigma.mpr
    change (i-j)∈Ioc 0 L ∧ j∈range (L-(i-j))
    simp only [mem_Ioc,mem_range]; omega
  · rintro ⟨h,n⟩ hp
    obtain ⟨hh,hn⟩ := mem_sigma.mp hp
    have hr : 0< h ∧ h≤ L := mem_Ioc.mp hh
    have hn' : n< L-h := mem_range.mp hn
    apply mem_sigma.mpr
    change n+h∈range L ∧ n∈range (n+h)
    simp only [mem_range]; omega
  · rintro ⟨i,j⟩ hp
    have hj : j< i := mem_range.mp (mem_sigma.mp hp).2
    change (⟨j+(i-j),j⟩ : Σ _ : ℕ,ℕ)=⟨i,j⟩
    rw [show j+(i-j)=i by omega]
  · rintro ⟨h,n⟩ _
    simp
  · rintro ⟨i,j⟩ hp
    have hj : j< i := mem_range.mp (mem_sigma.mp hp).2
    change f i*conj (f j)=f (j+(i-j))*conj (f j)
    rw [show j+(i-j)=i by omega]

/-- The exact finite differencing bound keeps the true overlap of the two shifted windows. -/
theorem difference_bound (f : ℕ→ℂ) (L : ℕ) (hf : ∀ n < L, ‖f n‖=1) :
    ‖∑ n∈range L,f n‖^2 ≤ (L:ℝ)+2*∑ h∈Ioc 0 L, ‖∑ n∈range (L-h),f (n+h)*conj (f n)‖ := by
  let W := ∑ n∈range L,f n
  let D := ∑ n∈range L,f n*conj (f n)
  let T := triangle f L
  have hD : ‖D‖≤ L := by
    apply (norm_sum_le ..).trans
    calc _ ≤ ∑ _n∈range L,(1:ℝ) := sum_le_sum (fun n hn => by simp [hf n (mem_range.mp hn)])
         _ = _ := by simp
  have hT : ‖T‖≤∑ h∈Ioc 0 L, ‖∑ n∈range (L-h),f (n+h)*conj (f n)‖ := by
    change ‖triangle f L‖≤ _; rw [triangle_by_shift]; exact norm_sum_le ..
  have hnorm : ‖W‖^2=‖W*conj W‖ := by rw [norm_mul,Complex.norm_conj,sq]
  change ‖W‖^2 ≤ _
  rw [hnorm,square_sum_identity]
  change ‖D+T+conj T‖≤ _
  have htri := norm_add_le (D+T) (conj T)
  rw [Complex.norm_conj] at htri
  linarith only [htri,norm_add_le D T,hD,hT]

/-- A large quadratic progression has a top coefficient close to a rational at the inverse-square scale. -/
theorem quadratic_inverse {L : ℕ} (hL : 0 < L) {δ : ℝ} (hδ : 0 <δ) (hδ1 : δ ≤1)
    (hscale : 32 ≤δ^2*(L:ℝ)) (hroom : (MinorArcs.Spectrum.recurrenceSize (δ^2/8):ℝ)*(16/(δ^2*L)) ≤1/2)
    (f : ℕ→ℂ) (hf : ∀ n < L, ‖f n‖=1) {v : ℂ} (hv : ‖v‖=1)
    (hquad : ∀ h ≤ L, ∃ u : ℂ, ‖u‖=1 ∧ ∀ n < L-h, f (n+h)*conj (f n)=u*(v^h)^n)
    (hlarge : δ*(L:ℝ) ≤‖∑ n∈range L,f n‖) :
    ∃ q : ℕ, 0 < q ∧ q < MinorArcs.Spectrum.recurrenceSize (δ^2/8) ∧ ‖v^q-1‖≤512*q/(δ^4*(L:ℝ)^2) := by
  let d := δ^2/8
  let P := ⌈δ^2*(L:ℝ)/16⌉₊
  let I := Ioc 0 L
  let B := fun h => ‖∑ n∈range (L-h),(v^h)^n‖
  let S := (Ico P L).filter (fun h => d*L ≤ B h)
  have hLp : 0 <(L:ℝ) := by exact_mod_cast hL
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd1 : d ≤1 := by dsimp only [d]; linarith only [pow_le_one₀ hδ.le hδ1 (n:=2)]
  have hP : 0 < P := Nat.ceil_pos.mpr (by positivity)
  have hPlo : δ^2*(L:ℝ)/16 ≤ (P:ℝ) := Nat.le_ceil _
  have hPhi : (P:ℝ) ≤ d*L := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤δ^2*(L:ℝ)/16)
    change (P:ℝ) < _ at h; dsimp only [d]; linarith
  have hB (h : ℕ) : B h ≤(L:ℝ) := by
    apply (norm_sum_le ..).trans
    calc _ = ((L-h:ℕ):ℝ) := by simp [norm_pow,hv]
         _ ≤ _ := Nat.cast_le.mpr (Nat.sub_le ..)
  have hcorr (h : ℕ) (hh : h∈I) : ‖∑ n∈range (L-h), f (n+h)*conj (f n)‖=B h := by
    obtain ⟨u,hu,he⟩ := hquad h (mem_Ioc.mp hh).2
    rw [show (∑ n∈range (L-h),f (n+h)*conj (f n))=u*∑ n∈range (L-h),(v^h)^n by
      rw [mul_sum]; exact sum_congr rfl (fun n hn => he n (mem_range.mp hn)),norm_mul,hu,one_mul]
  have hsum := difference_bound f L hf
  rw [show (∑ h∈Ioc 0 L, ‖∑ n∈range (L-h),f (n+h)*conj (f n)‖) = ∑ h∈I,B h from sum_congr rfl hcorr] at hsum
  have hS : S ⊆ I := by
    intro h hh
    obtain ⟨hP',hL'⟩ := mem_Ico.mp (mem_filter.mp hh).1
    exact mem_Ioc.mpr ⟨hP.trans_le hP',hL'.le⟩
  have hrow (h : ℕ) (hh : h∈I) : B h ≤ d*L+(if h < P then (L:ℝ) else 0)+(if h∈S then (L:ℝ) else 0) := by
    by_cases hsmall : h < P
    · rw [ite_eq_left hsmall]; split <;> linarith [hB h,mul_nonneg hd.le hLp.le]
    · rw [ite_eq_right hsmall,add_zero]
      by_cases hyes : h∈S
      · rw [ite_eq_left hyes]; linarith only [hB h,mul_nonneg hd.le hLp.le]
      · rw [ite_eq_right hyes,add_zero]
        rcases lt_or_eq_of_le (mem_Ioc.mp hh).2 with hlower | rfl
        · exact (lt_of_not_ge (fun hv => hyes (mem_filter.mpr ⟨mem_Ico.mpr ⟨le_of_not_gt hsmall,hlower⟩,hv⟩))).le
        · simpa only [B,Nat.sub_self,range_zero,sum_empty,norm_zero] using mul_nonneg hd.le hLp.le
  have hthin : (I.filter (fun h => h < P)).card ≤ P := (card_le_card (show I.filter (fun h => h < P) ⊆ range P
    from fun h hh => mem_range.mpr (mem_filter.mp hh).2)).trans_eq (card_range _)
  have hcut : I.filter (fun h => h∈S)=S := by ext h; simp only [mem_filter,and_iff_right_iff_imp]; exact fun hh => hS hh
  have htotal : (∑ h∈I,B h) ≤ (L:ℝ)*(d*L)+P*L+(S.card:ℝ)*L := by
    have h := sum_le_sum hrow
    simp only [sum_add_distrib,←sum_filter,hcut,sum_const,nsmul_eq_mul,show I.card=L by simp [I]] at h
    apply h.trans
    linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hthin : ((I.filter (fun h => h < P)).card:ℝ) ≤ P) hLp.le]
  have hden : d*(L:ℝ) ≤ S.card := by
    have hs := (pow_le_pow_left₀ (mul_nonneg hδ.le hLp.le) hlarge 2).trans hsum
    have h₁ := mul_le_mul_of_nonneg_right hPhi hLp.le
    have h₂ := mul_le_mul_of_nonneg_right hscale hLp.le
    apply le_of_mul_le_mul_right _ hLp
    dsimp only [d] at hs h₁ htotal ⊢
    linarith only [hs,h₁,h₂,htotal]
  have close (h : ℕ) (hh : h∈S) : ‖v^h-1‖≤16/(δ^2*L) := by
    have hprod := congrArg norm (geom_sum_mul (v^h) (L-h))
    rw [norm_mul] at hprod
    have hup := norm_sub_le ((v^h)^(L-h)) 1
    simp only [norm_pow,hv,one_pow,norm_one] at hup
    have hbig := (mul_le_mul_of_nonneg_right (mem_filter.mp hh).2 (norm_nonneg (v^h-1))).trans (hprod.le.trans hup)
    apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hδ) hLp)).mpr
    dsimp only [d] at hbig
    linarith only [hbig]
  have hm : 4896*(1/(d/2))^4 < (MinorArcs.Spectrum.recurrenceSize d:ℝ) := by
    simp only [MinorArcs.Spectrum.recurrenceSize,Nat.cast_add,Nat.cast_one]; exact Nat.lt_floor_add_one _
  obtain ⟨q,hq,hqm,hh⟩ := MinorArcs.Spectrum.rotation_recurrence hP hL S (filter_subset ..) hd hd1 hden hm hroom hv close
  refine ⟨q,hq,hqm,hh.trans ?_⟩
  calc _ ≤ (2*(q:ℝ)*(16/(δ^2*L)))/(δ^2*L/16) := div_le_div_of_nonneg_left (by positivity) (by positivity) hPlo
       _ = _ := by ring

/-- Restricting the product phase to a lattice progression gives the required quadratic coefficient. -/
theorem hyperbola_line_inverse {L : ℕ} (hL : 0 < L) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1)
    (hscale : 32≤δ^2*(L:ℝ)) (hroom : (MinorArcs.Spectrum.recurrenceSize (δ^2/8):ℝ)*(16/(δ^2*L))≤1/2)
    (p r a b : ℤ) {w : ℂ} (hw : ‖w‖=1)
    (hlarge : δ*(L:ℝ) ≤ ‖∑ n∈range L, w^((p+(n:ℤ)*a)*(r-(n:ℤ)*b))‖) :
    ∃ q : ℕ, 0< q ∧ q < MinorArcs.Spectrum.recurrenceSize (δ^2/8) ∧
      ‖w^((2:ℤ)*a*b*q)-1‖≤512*q/(δ^4*(L:ℝ)^2) := by
  let m := fun n : ℕ => (p+(n:ℤ)*a)*(r-(n:ℤ)*b)
  let f := fun n : ℕ => w^(m n)
  let v := w^(-2*a*b)
  have hw0 : w≠0 := by intro h; simp [h] at hw
  have hunit (s : ℤ) : ‖w^s‖=1 := by rw [norm_zpow,hw,one_zpow]
  have hpow (s : ℤ) (n : ℕ) : (w^s)^n=w^(s*n) := by rw [zpow_mul,zpow_natCast]
  have hquad (h : ℕ) (_ : h≤ L) : ∃ u : ℂ, ‖u‖=1 ∧ ∀ n< L-h, f (n+h)*conj (f n)=u*(v^h)^n := by
    let c : ℤ := (h:ℤ)*(a*r-b*p)-a*b*(h:ℤ)^2
    refine ⟨w^c,hunit _,?_⟩
    intro n _
    have hfactor : f (n+h)=(w^c*(v^h)^n)*f n := by
      change w^(m (n+h)) = (w^c*((w^(-2*a*b))^h)^n)*w^(m n)
      rw [hpow,hpow,←zpow_add₀ hw0,←zpow_add₀ hw0]
      congr 1
      dsimp only [m,c]; push_cast; ring
    rw [hfactor,mul_assoc,Complex.mul_conj',show ‖f n‖=1 from hunit _,Complex.ofReal_one,one_pow,mul_one]
  obtain ⟨q,hq,hqm,hh⟩ := quadratic_inverse hL hδ hδ1 hscale hroom f (fun n _ => hunit _) (hunit (-2*a*b)) hquad hlarge
  have heq : v^q=(w^((2:ℤ)*a*b*q))⁻¹ := by
    dsimp only [v]; rw [hpow,←zpow_neg]; congr 1; ring
  rw [heq] at hh
  refine ⟨q,hq,hqm,?_⟩
  have he := MinorArcs.Spectrum.phase_ratio_norm (u:=1) (hunit ((2:ℤ)*a*b*q))
  rw [one_div,norm_sub_rev 1] at he
  rwa [←he]

/-- Two applications of the rotation estimate gain the product of the two side lengths. -/
theorem rectangular_recurrence {M N x y : ℕ} (hM : 0 < M) (hN : 0 < N) {δ ε : ℝ} (hδ : 0 <δ) (hδ1 : δ ≤1) (hε : 0 ≤ε)
    (rows : ℕ→Finset ℕ) (hrows : ∀ a∈Ico x (x+M), rows a ⊆ Ico y (y+N))
    (hdense : 2*δ*(M:ℝ)*N ≤ ∑ a∈Ico x (x+M),((rows a).card:ℝ)) {w : ℂ} (hw : ‖w‖=1)
    (hret : ∀ a∈Ico x (x+M), ∀ b∈rows a, ‖w^(a*b)-1‖≤ε) :
    let r := MinorArcs.Spectrum.recurrenceSize (δ/2)
    let density := δ/(r:ℝ)
    let s := MinorArcs.Spectrum.recurrenceSize (density/2)
    4 ≤δ*(N:ℝ) → (r:ℝ)*(2*ε) ≤1/2 → 4 ≤ density*(M:ℝ) → (s:ℝ)*(32*r*ε/(δ*N)) ≤1/2 →
    ∃ q : ℕ, 0 < q ∧ q < r*s ∧ ‖w^q-1‖≤256*(q:ℝ)*ε/(δ*density*M*N) := by
  let r := MinorArcs.Spectrum.recurrenceSize (δ/2)
  let density := δ/(r:ℝ)
  let s := MinorArcs.Spectrum.recurrenceSize (density/2)
  dsimp only
  intro hlen hsmall hlen' hsmall'
  let I := Ico x (x+M)
  let E := I.filter (fun n => δ*(N:ℝ) ≤(rows n).card)
  have hi : I.card=M := by simp [I]
  have hm : 0 <(M:ℝ) := by exact_mod_cast hM
  have hn : 0 <(N:ℝ) := by exact_mod_cast hN
  have hrp : 0 < r := Nat.zero_lt_succ _
  have hrr : 1 ≤(r:ℝ) := by exact_mod_cast hrp
  have hr : 0 <(r:ℝ) := by linarith
  have hdp : 0 < density := div_pos hδ hr
  have hd1 : density ≤1 := (div_le_one hr).mpr (hδ1.trans hrr)
  have hE : E ⊆ I := filter_subset ..
  have hrow (i : ℕ) (hi : i∈I) : (rows i).card ≤ N := by
    simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using card_le_card (hrows i hi)
  have hthin : (∑ i∈I \ E,((rows i).card:ℝ)) ≤(M:ℝ)*(δ*N) := calc
    _ ≤ ∑ _i∈I \ E,δ*N := sum_le_sum (fun i hi => (lt_of_not_ge (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩))).le)
    _ = ((I \ E).card:ℝ)*(δ*N) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card sdiff_subset).trans_eq hi)) (by positivity)
  have hrich : (∑ i∈E,((rows i).card:ℝ)) ≤ (E.card:ℝ)*N := calc
    _ ≤ ∑ _i∈E,(N:ℝ) := sum_le_sum (fun i hi => Nat.cast_le.mpr (hrow i (hE hi)))
    _ = _ := by simp
  have hEden : δ*(M:ℝ) ≤ E.card := by
    apply le_of_mul_le_mul_right _ hn
    have he := sum_sdiff (f:=fun i=>((rows i).card:ℝ)) hE
    change 2*δ*(M:ℝ)*N ≤ ∑ i∈I,((rows i).card:ℝ) at hdense
    linarith only [hdense,he,hthin,hrich]
  have hne : E.Nonempty := card_pos.mp (by exact_mod_cast (mul_pos hδ hm).trans_le hEden)
  have pick (a : ↥E) := MinorArcs.Spectrum.translated_recurrence hN (rows a) (hrows _ (hE a.property))
    hδ hδ1 hε hlen (mem_filter.mp a.property).2 hsmall (by rw [norm_pow,hw,one_pow] : ‖w^a.val‖=1)
    (u:=1) (fun b hb => by simpa only [pow_mul] using hret a (hE a.property) b hb)
  choose q hq hqr hprec using pick
  have hh : E.attach.Nonempty := by obtain ⟨a,ha⟩ := hne; exact ⟨⟨a,ha⟩,mem_attach _ _⟩
  obtain ⟨u,hu,hcount⟩ := MinorArcs.Spectrum.popular_key E.attach hh q (range r) (fun a _ => mem_range.mpr (hqr a))
  let G := E.attach.filter (fun a => q a=u)
  let S := G.image Subtype.val
  have hc : S.card=G.card := card_image_of_injective _ Subtype.val_injective
  have hsub : S ⊆ I := by intro i hi; obtain ⟨a,_,rfl⟩ := mem_image.mp hi; exact hE a.property
  have hden : density*(M:ℝ) ≤ S.card := by
    rw [card_attach,card_range] at hcount
    have hc' : (E.card:ℝ) ≤(r:ℝ)*S.card := by rw [hc]; exact_mod_cast hcount
    change δ/r*M ≤ _
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hr).mpr (by linarith only [hEden,hc'])
  obtain ⟨a,_,ha⟩ := mem_image.mp hu
  have hup : 0 < u := ha ▸ hq a
  have hur : u < r := ha ▸ hqr a
  have hscalar : (s:ℝ)*(2*(16*u*ε/(δ*N))) ≤1/2 := by
    apply le_trans _ hsmall'
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc _ = 32*(u:ℝ)*ε/(δ*N) := by ring
         _ ≤ _ := by gcongr
  have hgood (n : ℕ) (hn : n∈S) : ‖(w^u)^n-1‖ ≤ 16*u*ε/(δ*N) := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
    have he := hprec b
    rw [(mem_filter.mp hb).2,←pow_mul,Nat.mul_comm b.val u,pow_mul] at he
    exact he
  obtain ⟨v,hv,hvs,hvprec⟩ := MinorArcs.Spectrum.translated_recurrence hM S hsub hdp hd1 (by positivity : 0 ≤16*(u:ℝ)*ε/(δ*N))
    hlen' hden hscalar (by rw [norm_pow,hw,one_pow] : ‖w^u‖=1) (u:=1) hgood
  refine ⟨u*v,Nat.mul_pos hup hv,(Nat.mul_lt_mul_of_pos_right hur hv).trans_le (Nat.mul_le_mul_left _ hvs.le),?_⟩
  rw [pow_mul]
  exact hvprec.trans_eq (by push_cast; ring)

end QuadraticWindow

namespace LogTwist

private noncomputable def e (s : ℝ) : ℂ := Complex.exp (Complex.I*(s:ℂ))

private theorem unit (s : ℝ) : ‖e s‖=1 := by unfold e; rw [mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I]

private theorem add (s t : ℝ) : e (s+t)=e s*e t := by
  unfold e; rw [←Complex.exp_add]; congr 1; push_cast; ring

private theorem nat_mul (n : ℕ) (t : ℝ) : e ((n:ℝ)*t)=(e t)^n := by
  unfold e; rw [←Complex.exp_nat_mul]; congr 1; push_cast; ring

noncomputable def weight (T : ℝ) (n : ℕ) : ℂ := e (T*Real.log n)

private theorem root_center {q : ℕ} (hq : 0 < q) {x T ρ : ℝ} {z : ℂ} (hz : ‖z‖=1)
    (hnear : ‖z^q-e (T/x)‖≤ρ) : ∃ w : ℂ, ‖w‖=1 ∧ w^q=1 ∧ ‖z/w-e ((T/q)/x)‖≤2*ρ/q := by
  let p := e ((T/q)/x)
  have hp : ‖p‖=1 := unit _
  have hp0 : p≠0 := by intro h; simp [h] at hp
  have hqr : 0 <(q:ℝ) := by exact_mod_cast hq
  have hpq : p^q=e (T/x) := by rw [show p=e ((T/q)/x) from rfl,←nat_mul]; congr 1; field_simp
  let v := z^q/p^q
  have hv : ‖v‖=1 := by simp only [v,norm_div,norm_pow,hz,hp,one_pow,div_one]
  have hdist : ‖v-1‖≤ρ := (MinorArcs.Spectrum.phase_ratio_norm (by rw [norm_pow,hp,one_pow] : ‖p^q‖=1)).le.trans (hpq ▸ hnear)
  obtain ⟨b,hb,hbv,hh⟩ := MinorArcs.Spectrum.small_root hv hq
  have hb0 : b≠0 := by intro h; simp [h] at hb
  have hz0 : z≠0 := by intro h; simp [h] at hz
  let w := z/(b*p)
  have hw : ‖w‖=1 := by simp only [w,norm_div,norm_mul,hz,hb,hp,mul_one,div_one]
  refine ⟨w,hw,?_,?_⟩
  · dsimp only [w]; rw [div_pow,mul_pow,hbv,show v*p^q=z^q by dsimp only [v]; exact div_mul_cancel₀ _ (pow_ne_zero _ hp0),div_self (pow_ne_zero _ hz0)]
  · have he : z/w-p=(b-1)*p := by dsimp only [w]; field_simp
    change ‖z/w-p‖≤ _
    rw [he,norm_mul,hp,mul_one]
    apply (le_div_iff₀ hqr).mpr
    linarith only [hh,mul_le_mul_of_nonneg_left hdist (by norm_num : (0:ℝ) ≤2)]

private theorem log_increment_bounds {n : ℕ} (hn : 0 < n) :
    1/((n:ℝ)+1) ≤ Real.log (n+1:ℕ)-Real.log n ∧ Real.log (n+1:ℕ)-Real.log n ≤ 1/(n:ℝ) := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hn1 : 0<(n:ℝ)+1 := by positivity
  have he : Real.log (n+1:ℕ)-Real.log n = Real.log (((n:ℝ)+1)/n) := by
    rw [Real.log_div hn1.ne' hn0.ne',Nat.cast_add,Nat.cast_one]
  rw [he]
  refine ⟨?_,(Real.log_le_sub_one_of_pos (div_pos hn1 hn0)).trans_eq (by field_simp; ring)⟩
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (div_pos hn1 hn0))
  rw [inv_div]; apply le_of_eq; field_simp; ring

private theorem log_step {x n H : ℕ} (hx : 0 < x) (hxn : x ≤ n) (hn : n ≤ x+H) :
    |1/(x:ℝ)-(Real.log (n+1:ℕ)-Real.log n)| ≤ ((H:ℝ)+1)/(x:ℝ)^2 := by
  have hx0 : 0 <(x:ℝ) := by exact_mod_cast hx
  have hn0 : 0 <(n:ℝ) := by exact_mod_cast hx.trans_le hxn
  have hn1 : 0 <(n:ℝ)+1 := by positivity
  have hnx : (x:ℝ) ≤ n := by exact_mod_cast hxn
  have hnH : (n:ℝ) ≤(x:ℝ)+H := by exact_mod_cast hn
  obtain ⟨hlower,hupper⟩ := log_increment_bounds (hx.trans_le hxn)
  rw [abs_of_nonneg (sub_nonneg.mpr (hupper.trans (one_div_le_one_div_of_le hx0 hnx)))]
  calc
    _ ≤ 1/(x:ℝ)-1/((n:ℝ)+1) := sub_le_sub_left hlower _
    _ = ((n:ℝ)+1-x)/((x:ℝ)*(n+1)) := by field_simp
    _ ≤ ((H:ℝ)+1)/(x:ℝ)^2 := div_le_div₀ (by linarith) (by linarith) (sq_pos_of_pos hx0)
      (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hx0.le)

private theorem adjacent_weight {x n H : ℕ} (hx : 0 < x) (hxn : x ≤ n) (hn : n ≤ x+H)
    (T : ℝ) {v : ℂ} (hv : ‖v‖=1) {ρ : ℝ} (hnear : ‖v-e (T/x)‖≤ρ) :
    ‖v^n/weight T n-v^(n+1)/weight T (n+1)‖ ≤ ρ+|T| * (((H:ℝ)+1)/(x:ℝ)^2) := by
  let Δ := Real.log (n+1:ℕ)-Real.log n
  have he : weight T (n+1)=weight T n*e (T*Δ) := by
    rw [weight,weight,←add]; congr 1; dsimp only [Δ]; ring
  have hnz : ‖weight T n‖=1 := unit _
  have hd : ‖e (T*Δ)‖=1 := unit _
  have hn0 : weight T n≠0 := by intro h; simp [h] at hnz
  have hd0 : e (T*Δ)≠0 := by intro h; simp [h] at hd
  have hid : v^n/weight T n-v^(n+1)/weight T (n+1) = (v^n/weight T n)*(1-v/e (T*Δ)) := by
    rw [he,pow_succ]; ring
  rw [hid,norm_mul,norm_div,norm_pow,hv,one_pow,hnz,div_one,one_mul,norm_sub_rev 1,MinorArcs.Spectrum.phase_ratio_norm hd]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (e (T/x)) _).trans (add_le_add hnear _)
  apply (MinorArcs.Spectrum.angular_chord (T/x) (T*Δ)).trans
  rw [show T/x-T*Δ=T*(1/x-Δ) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left (log_step hx hxn hn) (abs_nonneg _)

/-- Bounded variation transfers a structured linear phase to one logarithmic twist and a rational phase. -/
theorem transfer_to_log_twist {x H t q : ℕ} (hx : 0 < x) (ht : t ≤ H) (hq : 0 < q) (f : ℕ→ℂ)
    {z : ℂ} (hz : ‖z‖=1) {T ρ B : ℝ} (hρ : 0 ≤ρ) (hB : 0 ≤ B)
    (hnear : ‖z^q-Complex.exp (Complex.I*((T/x:ℝ):ℂ))‖≤ρ)
    (hs : ∀ (w : ℂ), ‖w‖=1 → w^q=1 → ∀ j ≤ t,
      ‖∑ n∈Ioc x (x+j), f n*w^n*weight (T/q) n‖≤ B) :
    ‖∑ n∈Ioc x (x+t), f n*z^n‖ ≤ B*(1+(H:ℝ)*(2*ρ/q+|T/q| * (((H:ℝ)+1)/(x:ℝ)^2))) := by
  obtain ⟨w,hw,hwq,hclose⟩ := root_center hq hz hnear
  let τ := T/(q:ℝ)
  let g := fun n => (z/w)^n/weight τ n
  let a := fun n : ℕ => f n*w^n*weight τ n
  have hunit : ‖z/w‖=1 := by rw [norm_div,hz,hw,div_one]
  have hg (n : ℕ) : ‖g n‖=1 := by
    have hh : ‖weight τ n‖=1 := unit _
    rw [show g n=(z/w)^n/weight τ n from rfl,norm_div,norm_pow,hunit,one_pow,hh,div_one]
  have hw0 : w≠0 := by intro h; simp [h] at hw
  have heq (n : ℕ) : f n*z^n=a n*g n := by
    have hW : weight τ n≠0 := by intro h; have he : ‖weight τ n‖=1 := unit _; simp [h] at he
    dsimp only [a,g]; rw [div_pow]; field_simp
  have V : 0 ≤2*ρ/q+|τ| * (((H:ℝ)+1)/(x:ℝ)^2) := by positivity
  have h := window_variation_bound a g hB (hs w hw hwq) (hg (x+t)) (fun j hj => adjacent_weight hx
    (Nat.le_add_right x j) (Nat.add_le_add_left (hj.le.trans ht) _) τ hunit hclose)
  simp_rw [heq]
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) V) _) hB)

/-- Rational phases with a logarithmic twist varying by a fixed power of the logarithm across the window. -/
theorem moderate_log_twists (A b J : ℕ) :
    ∃ C : ℝ, 0< C ∧ ∃ S : ℕ, ∀ X H : ℕ, S≤ X → 2≤ X →
      (X:ℝ)^(17/36:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
      ∃ B : Finset ℕ, (B.card:ℝ) ≤ C*X/(Real.log X)^A ∧ ∀ x∈Ico X (2*X), x∉B →
      ∀ t≤ H, ∀ w : ℂ, ‖w‖=1 → RationalArcs.smallOrder X w b → ∀ T : ℝ, |T| * H ≤ (X:ℝ)*(Real.log X)^J →
        ‖∑ n∈Ioc x (x+t), ((ArithmeticFunction.vonMangoldt n-cramerWeight X n:ℝ):ℂ)*w^n*weight T n‖ ≤ H/(Real.log X)^A := by
  let K := A+(J+1)
  obtain ⟨C,hC,S,hmain⟩ := RationalArcs.rational_maximal K b
  obtain ⟨S',hS'⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2)
  refine ⟨C,hC,max S S',?_⟩
  intro X H hXS hX hlo hup
  let l := Real.log (X:ℝ)
  have hl : 2≤ l := hS' X (le_of_max_le_right hXS)
  have hlp : 0< l := by linarith
  have hpow : l^A≤ l^K := pow_le_pow_right₀ (by linarith) (by dsimp only [K]; omega)
  obtain ⟨B,hB,hrows⟩ := hmain X H (le_of_max_le_left hXS) hX hlo hup
  refine ⟨B,hB.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hlp _) hpow),?_⟩
  intro x hx hnot t ht w hw horder T hT
  let f := fun n : ℕ => ((ArithmeticFunction.vonMangoldt n-cramerWeight X n:ℝ):ℂ)*w^n
  have hxl := (mem_Ico.mp hx).1
  have hx0 : 0< x := by omega
  have hxr : 0<(x:ℝ) := by exact_mod_cast hx0
  have hstep (j : ℕ) (_ : j< t) : ‖weight T (x+j)-weight T (x+j+1)‖ ≤ |T|/x := by
    let n := x+j
    have hn0 : 0< n := by dsimp only [n]; omega
    obtain ⟨hlo,hhi⟩ := log_increment_bounds hn0
    have hnonneg : 0≤ Real.log (n+1:ℕ)-Real.log n := (by positivity : 0≤1/((n:ℝ)+1)).trans hlo
    apply (MinorArcs.Spectrum.angular_chord (T*Real.log n) (T*Real.log (n+1:ℕ))).trans
    rw [←mul_sub,abs_mul,abs_sub_comm,abs_of_nonneg hnonneg]
    exact (mul_le_mul_of_nonneg_left (hhi.trans (one_div_le_one_div_of_le hxr (Nat.cast_le.mpr (Nat.le_add_right x j))))
      (abs_nonneg T)).trans_eq (by ring)
  have hraw := window_variation_bound f (weight T) (x:=x) (t:=t) (B:=(H:ℝ)/l^K) (by positivity)
    (fun j hj => hrows x hx hnot j (hj.trans ht) w hw horder) (unit _) hstep
  have hbudget : (t:ℝ)*(|T|/x) ≤ l^J := calc
    _ = ((t:ℝ)*|T|)/x := by ring
    _ ≤ _ := (div_le_iff₀ hxr).mpr (by
      linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht : (t:ℝ)≤ H) (abs_nonneg T),hT,
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hxl : (X:ℝ)≤ x) (pow_nonneg hlp.le J)])
  have hcost : 1+(t:ℝ)*(|T|/x)≤ l^(J+1) := calc
    _ ≤ l^J+l^J := add_le_add (one_le_pow₀ (by linarith : 1≤ l)) hbudget
    _ ≤ _ := by rw [pow_succ]; linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg hlp.le J)]
  exact hraw.trans ((mul_le_mul_of_nonneg_left hcost (by positivity : 0≤(H:ℝ)/l^K)).trans_eq (by
    change (H:ℝ)/l^(A+(J+1))*l^(J+1)=H/l^A
    rw [pow_add l A (J+1)]; field_simp))

private theorem inverse_distance {a b : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) : ‖a⁻¹-b⁻¹‖=‖a-b‖ := by
  have ha0 : a≠0 := by intro h; simp [h] at ha
  have hb0 : b≠0 := by intro h; simp [h] at hb
  have he : a⁻¹-b⁻¹=(b-a)/(a*b) := by field_simp
  rw [he,norm_div,norm_mul,ha,hb,one_mul,div_one,norm_sub_rev]

/-- Removing the local linear phase from a logarithmic twist costs only the curvature across the window. -/
theorem transfer_from_linear {x H t : ℕ} (hx : 0 < x) (ht : t≤ H) (f : ℕ→ℂ) {w : ℂ}
    (T : ℝ) {B : ℝ} (hB : 0≤ B)
    (hs : ∀ j≤ t, ‖∑ n∈Ioc x (x+j), f n*(w*e (T/x))^n‖≤ B) :
    ‖∑ n∈Ioc x (x+t), f n*w^n*weight T n‖ ≤ B*(1+(H:ℝ)*(|T| * (((H:ℝ)+1)/(x:ℝ)^2))) := by
  let v := e (T/x)
  let f' := fun n : ℕ => f n*(w*v)^n
  let g := fun n : ℕ => v^n/weight T n
  have hv : ‖v‖=1 := unit _
  have hv0 : v≠0 := by intro h; simp [h] at hv
  have hg (n : ℕ) : ‖g n‖=1 := by
    have hwt : ‖weight T n‖=1 := unit _
    dsimp only [g]; rw [norm_div,norm_pow,hv,one_pow,hwt,div_one]
  have hEq (n : ℕ) : f n*w^n*weight T n = f' n*(g n)⁻¹ := by
    dsimp only [f',g]; rw [inv_div,mul_pow]; field_simp
  have hstep (j : ℕ) (hj : j< t) : ‖(g (x+j))⁻¹-(g (x+j+1))⁻¹‖ ≤ |T| * (((H:ℝ)+1)/(x:ℝ)^2) := by
    rw [inverse_distance (hg _) (hg _)]
    simpa only [g,v,zero_add] using adjacent_weight hx (Nat.le_add_right x j) (Nat.add_le_add_left (hj.le.trans ht) _)
      T hv (show ‖v-e (T/x)‖≤0 by simp [v])
  have hh := window_variation_bound f' (fun n => (g n)⁻¹) hB hs (by rw [norm_inv,hg,inv_one]) hstep
  simp_rw [hEq]
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ hB
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)) _

private theorem e_turns (T : ℝ) : e T=MinorArcs.phase (T/(2*Real.pi)) := by
  unfold e MinorArcs.phase
  rw [show 2*Real.pi*(T/(2*Real.pi))=T by field_simp [Real.pi_ne_zero],mul_comm Complex.I]

private theorem rational_translate {b B J X H : ℕ} {z w : ℂ} (hw : ‖w‖=1) (horder : RationalArcs.smallOrder X w b)
    (h : MinorArcs.nearRational X H B J (w*z)) : MinorArcs.nearRational X H (B+b) J z := by
  obtain ⟨d,hd,hdlog,hdp⟩ := horder
  obtain ⟨q,hq,hqlog,r,hr,hrp,hclose⟩ := h
  have hw0 : w≠0 := by intro h; simp [h] at hw
  have hperiod : (r/w)^(q*d)=1 := by
    rw [div_pow,pow_mul,hrp,one_pow,show w^(q*d)=(w^d)^q by rw [←pow_mul,Nat.mul_comm d q],hdp,one_pow,div_one]
  have he : ‖z-r/w‖=‖w*z-r‖ := by
    have hid : z-r/w=(w*z-r)/w := by field_simp
    rw [hid,norm_div,hw,div_one]
  refine ⟨q*d,Nat.mul_pos hq hd,?_,r/w,by rw [norm_div,hr,hw,div_one],hperiod,by rwa [he]⟩
  rw [Nat.cast_mul,pow_add]
  exact mul_le_mul hqlog hdlog (Nat.cast_nonneg _) (pow_nonneg (Real.log_natCast_nonneg X) _)

end LogTwist

namespace ShortPrimeWindows

open Finset ShortAPHeathBrown ShortAPBoxedHB

/-- Every additive or multiplicative twist uses the same finite dyadic boxes over the enclosing interval. -/
theorem weighted_boxes {X x t k : ℕ} (hk : 0 < k) (hlo : X≤ x) (hhi : x+t≤3*X) (w : ℕ→ℂ) :
    let U := rangeCutoff ((3*X:ℕ):ℝ) k
    (∑ n∈Ioc x (x+t), (ArithmeticFunction.vonMangoldt n:ℂ)*w n) =
      ∑ j∈range k, ((-1:ℂ)^j*(k.choose (j+1):ℂ))*∑ b∈activeChoices (3*X) U j X (3*X:ℕ),
        ∑ n∈Ioc x (x+t), (boxProduct U j b n:ℂ)*w n := by
  let U := rangeCutoff ((3*X:ℕ):ℝ) k
  let I := Ioc x (x+t)
  have hN (n : ℕ) (hn : n∈I) : n≤3*X := (mem_Ioc.mp hn).2.trans hhi
  have hmiddle (n : ℕ) (hn : n∈I) : n∈shortWindow (X:ℝ) ((3*X:ℕ):ℝ) :=
    mem_shortWindow.mpr ⟨by exact_mod_cast hlo.trans_lt (mem_Ioc.mp hn).1,by exact_mod_cast hN n hn⟩
  have he := heathBrown_weighted_sum U k I w (fun n hn => lt_rangeCutoff_power (Nat.cast_nonneg (3*X)) hk
    (by exact_mod_cast hN n hn))
  dsimp only
  apply he.trans
  apply sum_congr rfl
  intro j _
  apply congrArg (fun v : ℂ => ((-1:ℂ)^j*(k.choose (j+1):ℂ))*v)
  have hboxes (n : ℕ) (hn : n∈I) : block U j n=∑ b∈activeChoices (3*X) U j X (3*X:ℕ),boxProduct U j b n := by
    rw [block_apply_eq_sum_fixed_boxes (3*X) U j n (hN n hn)]
    symm
    apply sum_subset (filter_subset ..)
    intro b hb hnot
    by_contra h
    exact hnot (mem_filter.mpr ⟨hb,n,hmiddle n hn,h⟩)
  calc
    _ = ∑ n∈I,∑ b∈activeChoices (3*X) U j X (3*X:ℕ), (boxProduct U j b n:ℂ)*w n := by
      apply sum_congr rfl
      intro n hn
      rw [hboxes n hn,Complex.ofReal_sum,sum_mul]
    _ = _ := sum_comm

abbrev BoxSlot (k : ℕ) := Σ j : Fin k, Choice j.val

noncomputable def family (X k : ℕ) : Finset (BoxSlot k) :=
  (univ : Finset (Fin k)).sigma (fun j => activeChoices (3*X) (rangeCutoff ((3*X:ℕ):ℝ) k) j.val X (3*X:ℕ))

noncomputable def boxSum {k : ℕ} (X x t : ℕ) (b : BoxSlot k) (w : ℕ→ℂ) : ℂ :=
  ∑ n∈Ioc x (x+t), (boxProduct (rangeCutoff ((3*X:ℕ):ℝ) k) b.1.val b.2 n:ℂ)*w n

private noncomputable def signedCoefficient {k : ℕ} (b : BoxSlot k) : ℂ := (-1:ℂ)^b.1.val*(k.choose (b.1.val+1):ℂ)

private theorem family_expansion {X x t k : ℕ} (hk : 0 < k) (hlo : X≤ x) (hhi : x+t≤3*X) (w : ℕ→ℂ) :
    (∑ n∈Ioc x (x+t), (ArithmeticFunction.vonMangoldt n:ℂ)*w n) =
      ∑ b∈family X k, signedCoefficient b*boxSum X x t b w := by
  apply (weighted_boxes hk hlo hhi w).trans
  dsimp only [family]
  rw [sum_sigma]
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  rfl

theorem family_count {X k : ℕ} (hX : 0 < X) (hk : 0 < k) :
    (family X k).card ≤ k*(Nat.log 2 (3*X)+2)^(2*k) := by
  let U := rangeCutoff ((3*X:ℕ):ℝ) k
  have hcap := (rangeCutoff_bounds (by exact_mod_cast (show 1≤3*X by omega) : (1:ℝ)≤(3*X:ℕ)) hk).2
  rw [Nat.floor_natCast] at hcap
  unfold family
  rw [card_sigma]
  calc
    _ ≤ ∑ _j : Fin k,(Nat.log 2 (3*X)+2)^(2*k) := by
      apply sum_le_sum
      intro j _
      apply (card_activeChoices_le (3*X) U j.val X (3*X:ℕ) hcap).trans
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 j.isLt)
    _ = _ := by simp

private theorem box_witness {X x t k : ℕ} (hk : 0 < k) (hlo : X≤ x) (hhi : x+t≤3*X) (w : ℕ→ℂ) {lam : ℝ}
    (hpos : 0< lam) (hlarge : lam ≤ ‖∑ n∈Ioc x (x+t), (ArithmeticFunction.vonMangoldt n:ℂ)*w n‖) :
    ∃ b∈family X k, lam ≤ ((family X k).card:ℝ)*(2:ℝ)^k*‖boxSum X x t b w‖ := by
  rw [family_expansion hk hlo hhi] at hlarge
  have hne : (family X k).Nonempty := by
    by_contra! he
    rw [he,sum_empty,norm_zero] at hlarge
    linarith
  obtain ⟨b,hb,hmax⟩ := (family X k).exists_max_image (fun p => ‖boxSum X x t p w‖) hne
  refine ⟨b,hb,(hlarge.trans (norm_sum_le ..)).trans ?_⟩
  calc
    _ ≤ ∑ _p ∈ family X k,(2:ℝ)^k*‖boxSum X x t b w‖ := by
      apply sum_le_sum
      intro p hp
      have hcoeff : ‖signedCoefficient p‖ ≤ (2:ℝ)^k := by
        simpa only [signedCoefficient,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast] using
          (show (k.choose (p.1.val+1):ℝ)≤(2:ℝ)^k by exact_mod_cast Nat.choose_le_two_pow k (p.1.val+1))
      rw [norm_mul]
      exact mul_le_mul hcoeff (hmax p hp) (norm_nonneg _) (pow_nonneg (by norm_num) _)
    _ = _ := by simp; ring

/-- Large sums at different starts have a common dyadic box after two explicitly bounded counting losses. -/
theorem common_box {X k : ℕ} (hX : 0 < X) (hk : 0 < k) (E : Finset ℕ) (hne : E.Nonempty)
    (t : ℕ→ℕ) (w : ℕ→ℕ→ℂ) (hstarts : ∀ x∈E, X≤ x ∧ x+t x≤3*X) {lam : ℝ} (hp : 0< lam)
    (hlarge : ∀ x∈E, lam ≤ ‖∑ n∈Ioc x (x+t x), (ArithmeticFunction.vonMangoldt n:ℂ)*w x n‖) :
    let K := k*(Nat.log 2 (3*X)+2)^(2*k)
    ∃ b∈family X k, ∃ F ⊆ E, E.card≤ K*F.card ∧ ∀ x∈F, lam ≤ (K:ℝ)*(2:ℝ)^k*‖boxSum X x (t x) b (w x)‖ := by
  let K := k*(Nat.log 2 (3*X)+2)^(2*k)
  have hK := family_count hX hk
  have pick (x : ↥E) := box_witness hk (hstarts x x.property).1 (hstarts x x.property).2 (w x) hp (hlarge x x.property)
  choose key hmem hvalue using pick
  have hne' : E.attach.Nonempty := by obtain ⟨i,hi⟩ := hne; exact ⟨⟨i,hi⟩,mem_attach _ _⟩
  obtain ⟨b,hb,hcount⟩ := MinorArcs.Spectrum.popular_key E.attach hne' key (family X k) (fun x _ => hmem x)
  let P := E.attach.filter (fun x => key x=b)
  let F := P.image Subtype.val
  have hc : F.card=P.card := card_image_of_injective _ Subtype.val_injective
  have hsub : F ⊆ E := by intro x hx; obtain ⟨u,_,rfl⟩ := mem_image.mp hx; exact u.property
  obtain ⟨r,_,hr⟩ := mem_image.mp hb
  refine ⟨b,hr ▸ hmem r,F,hsub,?_,?_⟩
  · rw [card_attach] at hcount
    rw [hc]
    exact hcount.trans (Nat.mul_le_mul_right _ hK)
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have h := hvalue u
    rw [(mem_filter.mp hu).2] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) (by positivity)) (norm_nonneg _))

private theorem product_crossing {ι : Type*} [DecidableEq ι] (I : Finset ι) (s : ι→ℝ) {r : ℝ}
    (hr : 1 < r) (hpos : ∀ i∈I, 0 ≤ s i) (hcap : ∀ i∈I, s i ≤ r) (hbig : r ≤∏ i∈I,s i) :
    ∃ S ⊆ I, r ≤∏ i∈S,s i ∧ (∏ i∈S,s i) ≤ r^2 := by
  induction I using Finset.induction_on with
  | empty => simp only [prod_empty] at hbig; linarith
  | @insert i I hi ih =>
    by_cases h : r ≤∏ t∈I,s t
    · obtain ⟨S,hS,hlo,hhi⟩ := ih (fun t ht => hpos t (mem_insert_of_mem ht)) (fun t ht => hcap t (mem_insert_of_mem ht)) h
      exact ⟨S,hS.trans (subset_insert ..),hlo,hhi⟩
    · refine ⟨insert i I,subset_refl _,hbig,?_⟩
      rw [prod_insert hi,sq]
      exact mul_le_mul (hcap i (mem_insert_self ..)) (le_of_not_ge h)
        (prod_nonneg (fun t ht => hpos t (mem_insert_of_mem ht))) (by linarith)

/-- Either a factor group has intermediate length or the complement of one or two long factors is short. -/
private theorem split_scales {ι : Type*} [DecidableEq ι] (I : Finset ι) (s : ι→ℝ) {r M : ℝ}
    (hr : 1 < r) (hrM : r^2 ≤ M) (hmin : ∀ i∈I, 1/2 ≤ s i) (hbig : r ≤∏ i∈I,s i)
    (hmax : (2:ℝ)^I.card*(∏ i∈I,s i) < M^3) :
    (∃ S ⊆ I, r ≤∏ i∈S,s i ∧ (∏ i∈S,s i) ≤ M) ∨
    (∃ F ⊆ I, 1 ≤ F.card ∧ F.card ≤2 ∧ (∀ i∈F, M < s i) ∧ (∏ i∈I \ F,s i) < r) := by
  classical
  by_cases hmid : ∃ i∈I, r ≤ s i ∧ s i ≤ M
  · obtain ⟨i,hi,hlo,hhi⟩ := hmid
    exact Or.inl ⟨{i},singleton_subset_iff.mpr hi,by simpa using hlo,by simpa using hhi⟩
  let F := I.filter (fun i => M < s i)
  have hF : F ⊆ I := filter_subset ..
  have hs (i : ι) (hi : i∈I \ F) : s i ≤ r := by
    have h := mem_sdiff.mp hi
    have hle : s i ≤ M := le_of_not_gt (fun hg => h.2 (mem_filter.mpr ⟨h.1,hg⟩))
    exact (lt_of_not_ge (fun ht => hmid ⟨i,h.1,ht,hle⟩)).le
  have hpos (i : ι) (hi : i∈I) : 0 ≤ s i := by linarith [hmin i hi]
  by_cases hshort : r ≤∏ i∈I \ F,s i
  · obtain ⟨S,hS,hl,hu⟩ := product_crossing (I \ F) s hr (fun i hi => hpos i (mem_sdiff.mp hi).1) hs hshort
    exact Or.inl ⟨S,hS.trans sdiff_subset,hl,hu.trans hrM⟩
  · have hne : F.Nonempty := by
      by_contra! he
      rw [he,sdiff_empty] at hshort
      exact hshort hbig
    have hM : 1 ≤ M := (one_le_pow₀ hr.le (n:=2)).trans hrM
    have hmass : M^F.card ≤ (2:ℝ)^I.card*(∏ i∈I,s i) := calc
      _ = ∏ _i∈F,M := by simp
      _ ≤ ∏ i∈F,2*s i := prod_le_prod₀ (fun _ _ => by linarith) (fun i hi => by
        have hl := (mem_filter.mp hi).2; linarith [hpos i (hF hi)])
      _ ≤ ∏ i∈I,2*s i := prod_le_prod_of_subset_of_one_le₀ hF (fun i hi => by linarith [hpos i (hF hi)])
        (fun i hi _ => by linarith [hmin i hi])
      _ = _ := by rw [prod_mul_distrib,prod_const]
    have htwo : F.card ≤2 := by
      by_contra! h
      have hp := pow_le_pow_right₀ hM (by omega : 3 ≤ F.card)
      linarith only [hp,hmass,hmax]
    exact Or.inr ⟨F,hF,card_pos.mpr hne,htwo,fun i hi => (mem_filter.mp hi).2,lt_of_not_ge hshort⟩

open ShortAPDyadicPartition

noncomputable def groupLength {j : ℕ} (b : Choice j) (S : Finset (↥(blockIndices j))) : ℝ :=
  ∏ i∈S,scale (b i.val i.property)

noncomputable def groupFactor (U : ℕ) {j : ℕ} (b : Choice j) (S : Finset (↥(blockIndices j))) : ArithmeticFunction ℝ :=
  ∏ i∈S,boxFactor U j i.val (b i.val i.property)

theorem split_box (U : ℕ) {j : ℕ} (b : Choice j) (S : Finset (↥(blockIndices j))) :
    boxProduct U j b = groupFactor U b S * groupFactor U b ((blockIndices j).attach \ S) := by
  have hs : S ⊆ (blockIndices j).attach := fun _ _ => mem_attach ..
  rw [groupFactor,groupFactor,mul_comm,prod_sdiff hs]
  rfl

theorem group_support (U : ℕ) {j : ℕ} (b : Choice j) (S : Finset (↥(blockIndices j))) {n : ℕ}
    (hn : groupFactor U b S n≠0) : groupLength b S ≤ n ∧ (n:ℝ) ≤(4:ℝ)^S.card*groupLength b S := by
  have h := dyadic_convolution_box_scales S (fun i => factor U j i.val) (fun i => b i.val i.property)
    (fun i => isSharp j i.val) (x:=(n:ℝ)) (z:=(n:ℝ)) le_rfl le_rfl hn
  exact ⟨h.2,((div_le_iff₀ (by positivity)).mp h.1).trans_eq (by dsimp only [groupLength]; ring)⟩

/-- Each contributing box has a power-sized intermediate factor, or only one or two long smooth factors. -/
theorem box_regimes (k : ℕ) (hk : 200 ≤ k) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ j : Fin k, ∀ b ∈ activeChoices (3*X) (rangeCutoff ((3*X:ℕ):ℝ) k) j.val X (3*X:ℕ),
      let I := (blockIndices j.val).attach
      let U := rangeCutoff ((3*X:ℕ):ℝ) k
      (∃ S ⊆ I, (X:ℝ)^(1/100:ℝ) ≤ groupLength b S ∧ groupLength b S ≤ (X:ℝ)^(5/12:ℝ) ∧
        ∀ n : ℕ, groupFactor U b S n≠0 → (X:ℝ)^(1/100:ℝ) ≤ n ∧ (n:ℝ) ≤(X:ℝ)^(31/72:ℝ)) ∨
      (∃ F ⊆ I, 1 ≤ F.card ∧ F.card ≤2 ∧ (∀ i∈F, isSharp j.val i.val=false ∧ (X:ℝ)^(5/12:ℝ) < scale (b i.val i.property)) ∧
        groupLength b (I \ F) <(X:ℝ)^(1/100:ℝ) ∧ ∀ n : ℕ, groupFactor U b (I \ F) n≠0 → (n:ℝ) ≤(X:ℝ)^(1/40:ℝ)) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) <1/72)).comp hn
  filter_upwards [ht.eventually_ge_atTop ((4:ℝ)^(2*k)+3*(2:ℝ)^(2*k)+1),Filter.eventually_ge_atTop (3:ℕ)]
    with X hlarge hX
  intro j b hb
  let I := (blockIndices j.val).attach
  let U := rangeCutoff ((3*X:ℕ):ℝ) k
  let s := fun i : ↥(blockIndices j.val) => scale (b i.val i.property)
  let r := (X:ℝ)^(1/100:ℝ)
  let M := (X:ℝ)^(5/12:ℝ)
  have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hxp : 0 <(X:ℝ) := by linarith
  change (4:ℝ)^(2*k)+3*(2:ℝ)^(2*k)+1 ≤ (X:ℝ)^(1/72:ℝ) at hlarge
  have hI : I.card=2*(j.val+1) := by simp [I,blockIndices]
  have hk' : 0 < k := by omega
  have h3 : (1:ℝ) ≤(3*X:ℕ) := by exact_mod_cast (show 1 ≤3*X by omega)
  obtain ⟨hUp,hUcap⟩ := rangeCutoff_bounds h3 hk'
  rw [Nat.floor_natCast] at hUcap
  have hX2 : ((3*X:ℕ):ℝ) ≤ (X:ℝ)^2 := by
    have hx3 : (3:ℝ)≤X := by exact_mod_cast hX
    push_cast; nlinarith [mul_nonneg hxp.le (show 0≤(X:ℝ)-3 by linarith)]
  have hU : (U:ℝ) ≤ r := calc
    _ ≤ ((3*X:ℕ):ℝ)^(1/(k:ℝ)) := Nat.floor_le (by positivity)
    _ ≤ ((X:ℝ)^2)^(1/(k:ℝ)) := Real.rpow_le_rpow (Nat.cast_nonneg _) hX2 (by positivity)
    _ = (X:ℝ)^(2/(k:ℝ)) := by rw [←Real.rpow_two,←Real.rpow_mul hxp.le]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le ((div_le_iff₀ (by exact_mod_cast hk' : 0 <(k:ℝ))).mpr (by
      have he : (200:ℝ) ≤ k := by exact_mod_cast hk
      linarith))
  have hsc (i : ↥(blockIndices j.val)) := choice_scale_bounds (Nat.ne_of_gt hUp) hUcap (mem_filter.mp hb).1 i.property
  have hh := active_box_scales hb
  change (X:ℝ)/(4:ℝ)^(2*(j.val+1)) ≤ ∏ i∈I,s i ∧ (∏ i∈I,s i) ≤((3*X:ℕ):ℝ) at hh
  have h4 : (4:ℝ)^I.card ≤ (X:ℝ)^(1/72:ℝ) := by
    rw [hI]
    apply (pow_le_pow_right₀ (by norm_num : 1 ≤(4:ℝ)) (Nat.mul_le_mul_left 2 j.isLt)).trans
    linarith only [hlarge,pow_nonneg (by norm_num : (0:ℝ) ≤2) (2*k)]
  have h2 : 3*(2:ℝ)^I.card < (X:ℝ)^(1/8:ℝ) := by
    have hcmp := pow_le_pow_right₀ (by norm_num : 1 ≤(2:ℝ)) (Nat.mul_le_mul_left 2 j.isLt)
    change (2:ℝ)^(2*(j.val+1))≤(2:ℝ)^(2*k) at hcmp
    rw [hI]
    have hrpow := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1/72:ℝ) ≤1/8)
    linarith only [hlarge,hcmp,hrpow,pow_nonneg (by norm_num : (0:ℝ) ≤4) (2*k)]
  have hbigr : r ≤ (X:ℝ)/(4:ℝ)^I.card := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc _ ≤ r*(X:ℝ)^(1/72:ℝ) := mul_le_mul_of_nonneg_left h4 (by dsimp only [r]; positivity)
         _ = (X:ℝ)^((1/100:ℝ)+1/72) := (Real.rpow_add hxp ..).symm
         _ ≤ _ := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1/100:ℝ)+1/72 ≤1)
  rw [hI] at hbigr
  have hmax : (2:ℝ)^I.card*(∏ i∈I,s i) < M^3 := calc
    _ ≤ (2:ℝ)^I.card*((3*X:ℕ):ℝ) := mul_le_mul_of_nonneg_left hh.2 (by positivity)
    _ = (3*(2:ℝ)^I.card)*(X:ℝ) := by push_cast; ring
    _ < (X:ℝ)^(1/8:ℝ)*(X:ℝ) := mul_lt_mul_of_pos_right h2 hxp
    _ = (X:ℝ)^((1/8:ℝ)+1) := by rw [Real.rpow_add hxp,Real.rpow_one]
    _ ≤ M^3 := by dsimp only [M]; rw [←Real.rpow_natCast,←Real.rpow_mul hxp.le]; exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have hr : 1 < r := Real.one_lt_rpow hx (by norm_num)
  have hrM : r^2 ≤ M := by dsimp only [r,M]; rw [←Real.rpow_two,←Real.rpow_mul hxp.le]; exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have hrle : r ≤ M := (show r ≤ r^2 by simpa only [pow_one] using pow_le_pow_right₀ hr.le (by norm_num : 1 ≤2)).trans hrM
  rcases split_scales I s hr hrM (fun i _ => (hsc i).1) (hbigr.trans hh.1) hmax with ⟨S,hS,hs₁,hs₂⟩ | ⟨F,hF,h₁,h₂,hf,hshort⟩
  · refine Or.inl ⟨S,hS,hs₁,hs₂,?_⟩
    intro n hn
    obtain ⟨hmin,hmax⟩ := group_support U b S hn
    refine ⟨hs₁.trans hmin,hmax.trans ?_⟩
    calc _ ≤ (X:ℝ)^(1/72:ℝ)*M := mul_le_mul ((pow_le_pow_right₀ (by norm_num) (card_le_card hS)).trans h4) hs₂
           (prod_nonneg (fun i _ => (scale_pos _).le)) (by positivity)
         _ = _ := by dsimp only [M]; rw [←Real.rpow_add hxp]; norm_num
  · refine Or.inr ⟨F,hF,h₁,h₂,?_,hshort,?_⟩
    · intro i hi
      have hlong := hf i hi
      refine ⟨?_,hlong⟩
      cases he : isSharp j.val i.val with
      | false => rfl
      | true => exact (not_lt_of_ge (((hsc i).2.2 he).trans (hU.trans hrle)) hlong).elim
    · intro n hn
      have hbound := (group_support U b (I \ F) hn).2
      apply hbound.trans
      calc _ ≤ (X:ℝ)^(1/72:ℝ)*r := mul_le_mul ((pow_le_pow_right₀ (by norm_num) (card_le_card sdiff_subset)).trans h4) hshort.le
             (prod_nonneg (fun i _ => (scale_pos _).le)) (by positivity)
           _ = (X:ℝ)^((1/72:ℝ)+1/100) := (Real.rpow_add hxp ..).symm
           _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)

private theorem weight_eq_cpow {n : ℕ} (hn : 0 < n) (T : ℝ) :
    LogTwist.weight T n = (n:ℂ)^((T:ℂ)*Complex.I) := by
  have hn0 : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hn0,LogTwist.weight,LogTwist.e]
  congr 1
  have he : Complex.log (n:ℂ)=(Real.log (n:ℝ):ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg n)).symm
  rw [he]; push_cast; ring

open ShortAPWindowPerron MeasureTheory
open scoped Topology

/-- Multiplying the coefficients by an archimedean character translates the critical-line polynomial. -/
theorem shifted_polynomial (S : Finset ℕ) (hS : ∀ n∈S, 0 < n) (c : ℕ→ℂ) (T t : ℝ) :
    polynomial S (fun n => c n*LogTwist.weight T n) t = polynomial S c (t-T) := by
  unfold polynomial
  apply sum_congr rfl
  intro n hn
  have hn0 : (n:ℂ)≠0 := by exact_mod_cast (hS n hn).ne'
  have he : ShortAPExceptionalAmplitude.point (t-T)=ShortAPExceptionalAmplitude.point t-(T:ℂ)*Complex.I := by
    unfold ShortAPExceptionalAmplitude.point; push_cast; ring
  change c n*LogTwist.weight T n/(n:ℂ)^ShortAPExceptionalAmplitude.point t = c n/(n:ℂ)^ShortAPExceptionalAmplitude.point (t-T)
  rw [weight_eq_cpow (hS n hn),he,Complex.cpow_sub _ _ hn0,div_div_eq_mul_div]

/-- A mean for a fixed logarithmic twist is bounded by the translated Dirichlet-polynomial energy. -/
theorem sharp_twist_mean (S : Finset ℕ) (hS : ∀ n∈S, 0 < n) (c : ℕ→ℂ) (T : ℝ) {η X : ℝ}
    (hη : 0≤η) (hX : 0< X) :
    (∫ y in Set.Icc X (4*X), ‖sharpWindow S (fun n => c n*LogTwist.weight T n) η y‖) ≤
      (16*X*Real.sqrt X)*Real.sqrt ((1/(2*Real.pi))*∫ t : ℝ, ‖polynomial S c (t-T)*multiplier η t‖^2) := by
  let f := fun n => c n*LogTwist.weight T n
  have hr := residual_L1_le_tail S f (H:=0) hS hη hX
  have hz (y : ℝ) : ShortAPWindowPerron.residual S f η 0 y=sharpWindow S f η y := by simp [ShortAPWindowPerron.residual,ShortAPWindowPerron.truncated]
  simp_rw [hz] at hr
  apply hr.trans
  have hfull : (∫ t : ℝ, ‖polynomial S f t*multiplier η t‖^2) =
      ∫ t : ℝ, ‖polynomial S c (t-T)*multiplier η t‖^2 := by
    apply integral_congr_ae
    filter_upwards [] with t
    rw [show polynomial S f t=polynomial S c (t-T) from shifted_polynomial S hS c T t]
  rw [←hfull]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact setIntegral_le_integral (integrable_frequency_energy S f hS hη) (ae_of_all _ (fun t => sq_nonneg _))

noncomputable def characterPolynomial {q : ℕ} (c : ℕ→ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  polynomial (Icc 1 N) (fun n => c n*χ (n:ZMod q)) t

/-- The short spectral band may be centered at any height, uniformly in the coefficients. -/
theorem translated_hybrid_square (N Q : ℕ) {W : ℝ} (hQ : 1≤ Q) (hW : 1≤ W) (c : ℕ→ℂ) (T : ℝ) :
    (∑ q∈Icc 1 Q, ∑ χ∈ShortAP.primitiveChars q, ∫ u in -W..W, ‖characterPolynomial c N χ (T+u)‖^2) ≤
      (8*Real.pi)*(Real.pi+1)*((Q:ℝ)^2*W+N)*∑ n∈Icc 1 N, ‖c n‖^2/(n:ℝ) := by
  let p := ShortAPExceptionalAmplitude.point T
  let b := fun n : ℕ => c n/(n:ℂ)^p
  have hraw := ShortAP.hybrid_character_mean_square N Q W hQ hW b
  have heq {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ) :
      characterPolynomial c N χ (T+u) = ∑ n∈Icc 1 N,b n*χ (n:ZMod q)/(n:ℂ)^((u:ℂ)*Complex.I) := by
    unfold characterPolynomial polynomial
    apply sum_congr rfl
    intro n hn
    have hn0 : (n:ℂ)≠0 := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1).ne'
    have he : ShortAPExceptionalAmplitude.point (T+u) = p+(u:ℂ)*Complex.I := by
      dsimp only [p,ShortAPExceptionalAmplitude.point]; push_cast; ring
    change c n*χ (n:ZMod q)/(n:ℂ)^ShortAPExceptionalAmplitude.point (T+u) = _
    rw [he,Complex.cpow_add _ _ hn0]; dsimp only [b]; ring
  have hmass : (∑ n∈Icc 1 N, ‖b n‖^2)=∑ n∈Icc 1 N, ‖c n‖^2/(n:ℝ) := by
    apply sum_congr rfl
    intro n hn
    have hp : 0 < n := (mem_Icc.mp hn).1
    simp only [b,norm_div,Complex.norm_natCast_cpow_of_pos hp,p,ShortAPExceptionalAmplitude.point_re,
      ←Real.sqrt_eq_rpow,div_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [heq]
  rw [hmass] at hraw
  exact hraw

/-- One primitive character can be selected in the translated hybrid mean without changing its constant. -/
theorem primitive_band_square {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ∈ShortAP.primitiveChars q)
    (hq : 1≤ q) {W : ℝ} (hW : 1≤ W) (c : ℕ→ℂ) (N : ℕ) (T : ℝ) :
    (∫ u in -W..W, ‖characterPolynomial c N χ (T+u)‖^2) ≤
      (8*Real.pi)*(Real.pi+1)*((q:ℝ)^2*W+N)*∑ n∈Icc 1 N, ‖c n‖^2/(n:ℝ) := by
  let v := fun (i : ℕ) (ψ : DirichletCharacter ℂ i) => ∫ u in -W..W, ‖characterPolynomial c N ψ (T+u)‖^2
  have hv (i : ℕ) (ψ : DirichletCharacter ℂ i) : 0≤ v i ψ :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have h₁ : v q χ≤∑ ψ∈ShortAP.primitiveChars q,v q ψ := single_le_sum (fun ψ _ => hv q ψ) hχ
  have h₂ : (∑ ψ∈ShortAP.primitiveChars q,v q ψ) ≤ ∑ i∈Icc 1 q,∑ ψ∈ShortAP.primitiveChars i,v i ψ :=
    single_le_sum (fun i _ => sum_nonneg (fun ψ _ => hv i ψ)) (mem_Icc.mpr ⟨hq,le_rfl⟩)
  exact h₁.trans (h₂.trans (translated_hybrid_square N q hq hW c T))

private theorem continuous_character_polynomial {q : ℕ} (c : ℕ→ℂ) (N : ℕ) (χ : DirichletCharacter ℂ q) :
    Continuous (characterPolynomial c N χ) := by
  unfold characterPolynomial polynomial
  apply continuous_finsetSum _
  intro n hn
  have h0 : (n:ℂ)≠0 := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1).ne'
  simp only [Complex.cpow_def_of_ne_zero h0,ShortAPExceptionalAmplitude.point]
  fun_prop (disch := intro t; exact Complex.exp_ne_zero _)

/-- A saving for one factor persists in the translated band after taking the mean square of the other factor. -/
theorem product_band_square {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ∈ShortAP.primitiveChars q)
    (hq : 1≤ q) {W K : ℝ} (hW : 1≤ W) (c : ℕ→ℂ) (N : ℕ) (T : ℝ) (A : ℝ→ℂ) (hA : Continuous A)
    (hcap : ∀ u∈Set.Icc (-W) W, ‖A (T+u)‖≤ K) :
    (∫ u in -W..W, ‖A (T+u)*characterPolynomial c N χ (T+u)‖^2) ≤
      K^2*((8*Real.pi)*(Real.pi+1)*((q:ℝ)^2*W+N)*∑ n∈Icc 1 N, ‖c n‖^2/(n:ℝ)) := by
  have hP := (continuous_character_polynomial c N χ).comp (continuous_const.add continuous_id : Continuous (fun u : ℝ => T+u))
  have hf := hA.comp (continuous_const.add continuous_id : Continuous (fun u : ℝ => T+u))
  have hlhs : Continuous (fun u : ℝ => ‖A (T+u)*characterPolynomial c N χ (T+u)‖^2) := (hf.mul hP).norm.pow _
  have hrhs : Continuous (fun u : ℝ => K^2*‖characterPolynomial c N χ (T+u)‖^2) :=
    (continuous_const : Continuous (fun _ : ℝ => K^2)).mul (hP.norm.pow 2)
  have hpoint (u : ℝ) (hu : u∈Set.Icc (-W) W) : ‖A (T+u)*characterPolynomial c N χ (T+u)‖^2 ≤ K^2*‖characterPolynomial c N χ (T+u)‖^2 := by
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hcap u hu) 2) (sq_nonneg _)
  have h := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (by linarith : -W≤ W)
    (hlhs.intervalIntegrable ..) (hrhs.intervalIntegrable ..) hpoint
  rw [intervalIntegral.integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (primitive_band_square χ hχ hq hW c N T) (sq_nonneg K))

/-- For a primitive nonprincipal character a long smooth Heath--Brown factor saves every fixed logarithmic power in the band. -/
theorem smooth_factor_band (A b : ℕ) {κ : ℝ} (hκ : 0<κ) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q), 1< q → χ.IsPrimitive →
      (q:ℝ) ≤ 2*(Real.log X)^b → ∀ H j i l : ℕ, i< j+1 → X^κ≤ scale l → scale l≤4*X →
      ∀ W T : ℝ, 1≤ W → |T|+W≤ X → ∀ N : ℕ, ∀ c : ℕ→ℂ,
      (∫ u in -W..W, ‖ShortAPSmoothedFactor.boxPolynomial H j i l χ (ShortAPExceptionalAmplitude.point (T+u))*
        characterPolynomial c N χ (T+u)‖^2) ≤
        scale l/(Real.log X)^(2*A)*((8*Real.pi)*(Real.pi+1)*((q:ℝ)^2*W+N)*∑ n∈Icc 1 N, ‖c n‖^2/(n:ℝ)) := by
  filter_upwards [ShortAPSmallConductorHighFrequency.box_active_cap_eventually κ hκ b A,
    Filter.eventually_ge_atTop (2:ℝ)] with X hcap hX
  intro q χ hq hχ hqcap H j i l hi hlen hup W T hW hT N c
  have hx : 0< Real.log X := Real.log_pos (by linarith)
  have hp : 0 < q := by omega
  let : NeZero q := ⟨hp.ne'⟩
  have hχmem : χ∈ShortAP.primitiveChars q := by simp [ShortAP.primitiveChars,hp.ne',hχ]
  let f := fun t => ShortAPSmoothedFactor.boxPolynomial H j i l χ (ShortAPExceptionalAmplitude.point t)
  have hf : Continuous f := continuous_character_polynomial (fun n => (boxFactor H j i l n:ℂ)) ⌊4*scale l⌋₊ χ
  have hbound (u : ℝ) (hu : u∈Set.Icc (-W) W) : ‖f (T+u)‖≤ Real.sqrt (scale l)/(Real.log X)^A := by
    have habs : |T+u|≤ X := (abs_add_le ..).trans ((add_le_add le_rfl (abs_le.mpr hu)).trans hT)
    have he := hcap χ hq hχ hqcap (T+u) H j i l hi hlen hup habs
    apply (le_div_iff₀ (pow_pos hx _)).mpr
    change (‖f (T+u)‖+1)*(Real.log X)^A ≤ _ at he
    linarith only [he,pow_nonneg hx.le A]
  have he := product_band_square χ hχmem hp hW c N T f hf hbound
  have eq : (Real.sqrt (scale l)/(Real.log X)^A)^2=scale l/(Real.log X)^(2*A) := by
    rw [div_pow,Real.sq_sqrt (scale_pos l).le,←pow_mul,Nat.mul_comm A 2]
  rw [eq] at he
  exact he

/-- The high-height bound for a smooth factor includes the principal character and heights up to the square of the ambient scale. -/
theorem all_character_smooth_high (p b : ℕ) {κ : ℝ} (hκ : 0 <κ) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q), 0 < q → (q:ℝ) ≤2*(Real.log X)^b →
      ∀ t : ℝ, X^(99/200:ℝ) ≤ |t| → |t|≤ X^2 → ∀ H j i k : ℕ, i < j+1 → X^κ ≤ scale k → scale k ≤4*X →
      ‖ShortAPSmoothedFactor.boxPolynomial H j i k χ (ShortAPExceptionalAmplitude.point t)‖ ≤ Real.sqrt (scale k)/(Real.log X)^p := by
  let V := max 1 (4/κ)
  obtain ⟨C,δ,hC,hδ,_,hbox⟩ := ShortAPSmallConductorHighFrequency.box_high_frequency V (le_max_left ..)
  let σ := (κ/2)*δ
  have hσ : 0 <σ := by dsimp only [σ]; positivity
  filter_upwards [ThinBoundary.eventual_log_power b (κ/2) 4 (by positivity),
    ThinBoundary.eventual_log_power (p+1) σ (2*C) hσ,
    (tendsto_rpow_atTop (by positivity : 0 <κ/2)).eventually_ge_atTop 8,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) <1/200)).eventually_ge_atTop ((20:ℝ)^(49/100:ℝ)),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,Filter.eventually_ge_atTop (8:ℝ)] with X hqgrowth hsave h8 h20 hlog hX
  intro q χ hq hqcap t ht htx H j i k hi hN hNX
  let N := scale k
  let l := Real.log X
  let A := ⌊N/(q:ℝ)⌋₊
  have hxp : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hlp : 0 < l := by change 1 ≤ l at hlog; linarith
  have hq1 : 1 ≤(q:ℝ) := by exact_mod_cast hq
  have hqp : 0 <(q:ℝ) := by exact_mod_cast hq
  have hNp : 0 < N := scale_pos _
  have hN1 : 1 ≤ N := (Real.one_le_rpow hx1 hκ.le).trans hN
  have h2q : 2*(q:ℝ) ≤ X^(κ/2) := by linarith only [hqcap,hqgrowth]
  have hscale : (X^(κ/2))^2 = X^κ := by rw [←Real.rpow_two,←Real.rpow_mul hxp.le]; congr 1; ring
  have hyl : 2*X^(κ/2) ≤ N/(q:ℝ) := by
    apply (le_div_iff₀ hqp).mpr
    have hh := mul_le_mul_of_nonneg_left h2q (Real.rpow_nonneg hxp.le (κ/2))
    rw [←hscale] at hN
    change (X^(κ/2))^2 ≤ N at hN
    linarith only [hh,hN]
  have hA : X^(κ/2) ≤(A:ℝ) := by
    have hh := Nat.lt_floor_add_one (N/(q:ℝ)); change _ <(A:ℝ)+1 at hh
    linarith only [hyl,hh,h8]
  have hA8 : 8 ≤ A := by exact_mod_cast h8.trans hA
  have hAN : (A:ℝ) ≤ N := (Nat.floor_le (by positivity)).trans (div_le_self hNp.le hq1)
  have hAlow : (5*(A:ℝ))^(49/100:ℝ) ≤|t| := calc
    _ ≤ (20*X)^(49/100:ℝ) := Real.rpow_le_rpow (by positivity) (by linarith only [hAN,hNX]) (by norm_num)
    _ = (20:ℝ)^(49/100:ℝ)*X^(49/100:ℝ) := Real.mul_rpow (by norm_num) hxp.le
    _ ≤ X^(1/200:ℝ)*X^(49/100:ℝ) := mul_le_mul_of_nonneg_right h20 (Real.rpow_nonneg hxp.le _)
    _ = X^(99/200:ℝ) := by rw [←Real.rpow_add hxp]; norm_num
    _ ≤ _ := ht
  have hA1 : 1 ≤(A:ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
  have hV := le_max_right (1:ℝ) (4/κ)
  have hAup : |t|≤(A:ℝ)^V := calc
    _ ≤ X^2 := htx
    _ = (X^(κ/2))^(4/κ) := by rw [←Real.rpow_mul hxp.le,show κ/2*(4/κ)=2 by field_simp; norm_num,Real.rpow_two]
    _ ≤ (A:ℝ)^(4/κ) := Real.rpow_le_rpow (by positivity) hA (by positivity)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hA1 hV
  have he := hbox χ hq t H j i k hi hN1 hA8 hAlow hAup
  have hlogN : (Real.log (2*N))^(ShortAPSmoothedFactor.logDegree i) ≤2*l := by
    have hln := Real.log_le_log (by positivity : 0 <2*N) (by linarith : 2*N ≤8*X)
    rw [Real.log_mul (by norm_num) hxp.ne'] at hln
    have h8l := Real.log_le_log (by norm_num : (0:ℝ) <8) hX
    by_cases h : i=0
    · simp only [ShortAPSmoothedFactor.logDegree,ite_eq_left h,pow_one]; change Real.log (2*N) ≤2*Real.log X; linarith
    · simp only [ShortAPSmoothedFactor.logDegree,ite_eq_right h,pow_zero]; change 1 ≤2*Real.log X; linarith
  have hApos : 0 <(A:ℝ) := by linarith
  have hdec : (A:ℝ)^(-δ) ≤1/X^σ := calc
    _ = 1/(A:ℝ)^δ := by rw [Real.rpow_neg hApos.le,one_div]
    _ ≤ 1/(X^(κ/2))^δ := one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow (by positivity) hA hδ.le)
    _ = _ := by rw [←Real.rpow_mul hxp.le]
  have hsave' : (2*C*l)*l^p ≤ X^σ := by
    change (2*C)*(Real.log X)^(p+1) ≤ X^σ at hsave
    rw [pow_succ] at hsave; change (2*C*Real.log X)*(Real.log X)^p ≤ _; linarith only [hsave]
  apply (le_div_iff₀ (pow_pos hlp p)).mpr
  apply (mul_le_mul_of_nonneg_right he (pow_nonneg hlp.le p)).trans
  calc
    _ ≤ (C*(2*l)*Real.sqrt N*(1/X^σ))*l^p := by gcongr
    _ = Real.sqrt N*((2*C*l)*l^p/X^σ) := by ring
    _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) ((div_le_one (Real.rpow_pos_of_pos hxp _)).mpr hsave')

/-- The high-height oscillatory Möbius estimate also applies to the principal character. -/
theorem all_character_sharp_high (p b : ℕ) {κ : ℝ} (hκ : 0 <κ) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q), 0 < q → (q:ℝ) ≤2*(Real.log X)^b →
      ∀ t : ℝ, X^(99/200:ℝ) ≤|t| → |t|≤ X^2 → ∀ H j i k : ℕ, j+1 ≤ i → X^κ ≤ scale k → scale k ≤(H:ℝ) → (H:ℝ) ≤4*X →
      ‖ShortAPSmoothedFactor.boxPolynomial H j i k χ (ShortAPExceptionalAmplitude.point t)‖ ≤ Real.sqrt (scale k)/(Real.log X)^p := by
  obtain ⟨F,hpre⟩ := ShortAPMobiusHighPrefix.high_prefix (p+1) b (show 0 <κ/2 by positivity)
  obtain ⟨S,hS⟩ := Filter.eventually_atTop.mp hpre
  filter_upwards [Filter.eventually_ge_atTop S,Filter.eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 6,
    ThinBoundary.eventual_log_power F (99/200) ((2:ℝ)^F) (by norm_num)] with X hXS hX hlog hosc
  intro q χ hq hcap t ht htX H j i k hi hN hNH hHX
  let : NeZero q := ⟨hq.ne'⟩
  let l := Real.log X
  let N := scale k
  let a := min (2*N) (H:ℝ)
  change 6 ≤ l at hlog
  have hlp : 0 < l := by linarith
  have hxp : 0 < X := by linarith
  have hx2 : X ≤ X^2 := by nlinarith [mul_nonneg hxp.le (by linarith : 0 ≤ X-1)]
  have hNpos : 0 < N := scale_pos _
  have hNa : N ≤ a := le_min (by linarith) hNH
  have ha : a ≤2*N := min_le_left ..
  have hY : Real.log (X^2)=2*l := by simp only [l,Real.log_pow,Nat.cast_ofNat]
  have hqY : (q:ℝ) ≤2*(Real.log (X^2))^b := hcap.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hlp.le (by rw [hY]; change l ≤2*l; linarith) _) (by norm_num))
  have htY : (Real.log (X^2))^F ≤ |t| := by rw [hY,mul_pow]; exact hosc.trans ht
  have hYκ : (X^2)^(κ/2)=X^κ := by rw [←Real.rpow_two,←Real.rpow_mul hxp.le]; congr 1; ring
  have hprefix (y : ℝ) (hy : y∈Set.Icc N a) :
      ‖∑ n∈Ioc 0 ⌊y⌋₊, ShortAPMobiusRiesz.osc χ t n‖≤2*N/l^(p+1) := by
    have hylo : (X^2)^(κ/2) ≤ y := hYκ.le.trans (hN.trans hy.1)
    have hyhi : y ≤4*X^2 := hy.2.trans ((min_le_right ..).trans (hHX.trans (by linarith)))
    have h := hS (X^2) (hXS.trans hx2) q χ t y hqY htY htX hylo hyhi
    apply h.trans
    exact div_le_div₀ (by positivity : 0≤2*N) (hy.2.trans ha) (pow_pos hlp _)
      (pow_le_pow_left₀ hlp.le (by rw [hY]; linarith) _)
  have h := ShortAPMobiusHighCap.mobiusPoly_le_of_osc_prefix χ t hNpos hNa ha (by positivity) hprefix
  change ‖ShortAPSmoothedFactor.boxPolynomial H j i k χ (ShortAPSmallConductorMobius.critical t)‖ ≤ _
  rw [ShortAPMobiusLowCap.boxPolynomial_sharp_eq hi χ t, ShortAPSmallConductorMobius.sharpBoxPoly_eq hi χ t]
  apply h.trans
  have hr : N^(-(1/2:ℝ)) = (Real.sqrt N)⁻¹ := by rw [Real.rpow_neg hNpos.le,←Real.sqrt_eq_rpow]
  have hroot := Real.sqrt_pos.mpr hNpos
  calc _ = (6/l)*(Real.sqrt N/l^p) := by
         rw [hr,pow_succ]; field_simp [hroot.ne',hlp.ne']; nlinarith only [Real.sq_sqrt hNpos.le]
       _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hlp).mpr hlog)

/-- A long actual slot gives arbitrary savings in a translated mean for every primitive character, including modulus one. -/
theorem long_slot_band (p b : ℕ) {κ : ℝ} (hκ : 0 <κ) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q), 0 < q → χ∈ShortAP.primitiveChars q →
      (q:ℝ) ≤2*(Real.log X)^b → ∀ H j i k : ℕ, X^κ ≤ scale k → scale k ≤4*X →
      (j+1 ≤ i → scale k ≤(H:ℝ) ∧ (H:ℝ) ≤4*X) → ∀ W T : ℝ, 1 ≤ W → X^(99/200:ℝ)+W ≤|T| → |T|+W ≤ X^2 →
      ∀ N : ℕ, ∀ c : ℕ→ℂ, (∫ u in -W..W, ‖ShortAPSmoothedFactor.boxPolynomial H j i k χ (ShortAPExceptionalAmplitude.point (T+u))*
        characterPolynomial c N χ (T+u)‖^2) ≤ scale k/(Real.log X)^(2*p)*
        ((8*Real.pi)*(Real.pi+1)*((q:ℝ)^2*W+N)*∑ n∈Icc 1 N, ‖c n‖^2/(n:ℝ)) := by
  filter_upwards [all_character_smooth_high p b hκ,all_character_sharp_high p b hκ] with X hs hm
  intro q χ hq hχ hcap H j i k hN hup hsharp W T hW hlo hhi N c
  let f := fun t => ShortAPSmoothedFactor.boxPolynomial H j i k χ (ShortAPExceptionalAmplitude.point t)
  have hf : Continuous f := continuous_character_polynomial (fun n => (boxFactor H j i k n:ℂ)) ⌊4*scale k⌋₊ χ
  have hb (u : ℝ) (hu : u∈Set.Icc (-W) W) : ‖f (T+u)‖≤ Real.sqrt (scale k)/(Real.log X)^p := by
    have hU := abs_le.mpr hu
    have htL : X^(99/200:ℝ) ≤|T+u| := by
      have hh := abs_add_le (T+u) (-u)
      rw [add_neg_cancel_right,abs_neg] at hh
      linarith only [hlo,hU,hh]
    have htH := (abs_add_le T u).trans ((add_le_add le_rfl hU).trans hhi)
    by_cases h : i < j+1
    · exact hs χ hq hcap (T+u) htL htH H j i k h hN hup
    · have h' := le_of_not_gt h
      exact hm χ hq hcap (T+u) htL htH H j i k h' hN (hsharp h').1 (hsharp h').2
  have h := product_band_square χ hχ hq hW c N T f hf hb
  have he : (Real.sqrt (scale k)/(Real.log X)^p)^2=scale k/(Real.log X)^(2*p) := by
    rw [div_pow,Real.sq_sqrt (scale_pos k).le,←pow_mul,Nat.mul_comm p 2]
  rw [he] at h; exact h

noncomputable def groupCutoff {j : ℕ} (b : Choice j) (S : Finset (↥(blockIndices j))) : ℕ :=
  ∏ i∈S,⌊4*scale (b i.val i.property)⌋₊

private noncomputable def groupCoefficients (U : ℕ) {j : ℕ} (b : Choice j) (S : Finset (↥(blockIndices j))) : ArithmeticFunction ℂ :=
  ∏ i∈S,ShortAPSmoothedFactor.complexCoeffs (boxFactor U j i.val (b i.val i.property))

private theorem group_cutoff_le {j : ℕ} (b : Choice j) (S : Finset (↥(blockIndices j))) :
    (groupCutoff b S:ℝ) ≤(4:ℝ)^S.card*groupLength b S := by
  unfold groupCutoff groupLength
  rw [Nat.cast_prod]
  apply (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => Nat.floor_le
    (mul_nonneg (by norm_num : (0:ℝ) ≤4) (scale_pos (b i.val i.property)).le))).trans_eq
  rw [prod_mul_distrib,prod_const]

private theorem group_energy (U : ℕ) {j : ℕ} (b : Choice j) (S : Finset (↥(blockIndices j))) (N : ℕ) :
    (∑ n∈Icc 1 N, ‖groupCoefficients U b S n‖^2/(n:ℝ)) ≤ (1+Real.log N)^(S.card*S.card+2) := by
  let f := fun i : ↥(blockIndices j) => ShortAPSmoothedFactor.complexCoeffs (boxFactor U j i.val (b i.val i.property))
  let d := fun i : ↥(blockIndices j) => ShortAPSmoothedFactor.logDegree i.val
  let D := ∑ i∈S,d i
  have hD : D ≤1 := (sum_le_sum_of_subset (show S ⊆ (blockIndices j).attach from fun _ _ => mem_attach ..)).trans
    (ShortAPSmallConductorProduct.sampling_degree j)
  have hcoef (n : ℕ) : ‖groupCoefficients U b S n‖ ≤ ((ArithmeticFunction.zeta^S.card) n:ℝ)*(Real.log n)^D :=
    ShortAPComplementSampling.convolution_product_coeff S f d (fun i _ n hn =>
      ShortAPSmallConductorProduct.sampling_coeff U j i.val (b i.val i.property) n hn) n
  have h := ShortAPDivisor.critical_divisor_energy N S.card (D:ℝ) (Nat.cast_nonneg _) (fun n => groupCoefficients U b S n)
    (fun n _ => by simpa only [Real.rpow_natCast] using hcoef n)
  simp only [Real.rpow_natCast] at h
  have hlog := Real.log_natCast_nonneg N
  have hpow : (Real.log N)^D ≤ 1+Real.log N := calc
    _ ≤ (1+Real.log N)^D := pow_le_pow_left₀ hlog (by linarith) _
    _ ≤ _ := by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤1+Real.log N) hD
  apply h.trans
  calc _ ≤ (1+Real.log N)^2*(1+Real.log N)^(S.card*S.card) :=
         mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hlog D) hpow 2) (by positivity)
       _ = _ := by rw [pow_add]; ring

private theorem group_polynomial (U : ℕ) {j q : ℕ} (b : Choice j) (S : Finset (↥(blockIndices j)))
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    characterPolynomial (groupCoefficients U b S) (groupCutoff b S) χ t = ∏ i∈S,
      ShortAPSmoothedFactor.boxPolynomial U j i.val (b i.val i.property) χ (ShortAPExceptionalAmplitude.point t) :=
  ShortAPComplementSampling.factor_convolution_product S (fun i => ⌊4*scale (b i.val i.property)⌋₊)
    (fun i => ShortAPSmoothedFactor.complexCoeffs (boxFactor U j i.val (b i.val i.property))) χ
    (ShortAPExceptionalAmplitude.point t) (fun i _ => ShortAPSmallConductorProduct.sampling_support U j i.val (b i.val i.property))

private theorem single_out_factor (U : ℕ) {j q : ℕ} (b : Choice j) (i : ↥(blockIndices j)) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    let S := (blockIndices j).attach.erase i
    characterPolynomial (fun n => (boxProduct U j b n:ℂ)) (ShortAPBoxPerronBridge.cutoff j b) χ t =
      ShortAPSmoothedFactor.boxPolynomial U j i.val (b i.val i.property) χ (ShortAPExceptionalAmplitude.point t)*
        characterPolynomial (groupCoefficients U b S) (groupCutoff b S) χ t := by
  dsimp only
  unfold characterPolynomial
  rw [ShortAPBoxPerronBridge.polynomial_eq_factors]
  change _ = _*characterPolynomial (groupCoefficients U b ((blockIndices j).attach.erase i))
    (groupCutoff b ((blockIndices j).attach.erase i)) χ t
  rw [group_polynomial]
  exact (mul_prod_erase _ _ (mem_attach _ i)).symm

/-- Complete a long-slot band estimate with the actual complementary divisor coefficients of the same box. -/
theorem complete_box_band (p v : ℕ) {κ : ℝ} (hκ : 0 <κ) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q), 0 < q → χ∈ShortAP.primitiveChars q →
    (q:ℝ) ≤2*(Real.log X)^v → ∀ U j : ℕ, ∀ b : Choice j, ∀ i : ↥(blockIndices j), X^κ ≤ scale (b i.val i.property) →
    scale (b i.val i.property) ≤4*X → (j+1 ≤ i.val → scale (b i.val i.property) ≤ U ∧ (U:ℝ) ≤4*X) →
    ∀ W T : ℝ, 1 ≤ W → X^(99/200:ℝ)+W ≤|T| → |T|+W ≤ X^2 →
    let S := (blockIndices j).attach.erase i
    let N := groupCutoff b S
    (∫ u in -W..W, ‖characterPolynomial (fun n => (boxProduct U j b n:ℂ)) (ShortAPBoxPerronBridge.cutoff j b) χ (T+u)‖^2) ≤
      scale (b i.val i.property)/(Real.log X)^(2*p)*((8*Real.pi)*(Real.pi+1)*((q:ℝ)^2*W+N)*
        (1+Real.log N)^(S.card*S.card+2)) := by
  filter_upwards [long_slot_band p v hκ,Filter.eventually_ge_atTop (2:ℝ)] with X hband hX
  intro q χ hq hχ hqmax U j b i hlen hup hsharp W T hW hlo hhigh
  let S := (blockIndices j).attach.erase i
  let N := groupCutoff b S
  have hxlog := Real.log_nonneg (by linarith : 1 ≤ X)
  have h := hband χ hq hχ hqmax U j i.val (b i.val i.property) hlen hup hsharp W T hW hlo hhigh N (groupCoefficients U b S)
  dsimp only
  simp_rw [single_out_factor U b i χ]
  have hconst : 0 ≤(8*Real.pi)*(Real.pi+1)*((q:ℝ)^2*W+N) := by positivity
  apply h.trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (group_energy U b S N) hconst)
    (div_nonneg (scale_pos _).le (pow_nonneg hxlog _))

/-- A polynomial-size factor whose length fits the spectral bandwidth yields every logarithmic saving for its entire box. -/
theorem box_band_saving (A v k J : ℕ) (hk : 0 < k) {κ : ℝ} (hκ : 0 <κ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q), 0 < q → χ∈ShortAP.primitiveChars q →
    (q:ℝ) ≤2*(Real.log X)^v → ∀ j : Fin k, ∀ b∈activeChoices (3*X) (rangeCutoff ((3*X:ℕ):ℝ) k) j.val X (3*X:ℕ),
    ∀ i : ↥(blockIndices j.val), (X:ℝ)^κ ≤ scale (b i.val i.property) → ∀ W T : ℝ, 1 ≤ W →
    scale (b i.val i.property)*(q:ℝ)^2*W ≤ (X:ℝ)*(Real.log X)^J →
    (X:ℝ)^(99/200:ℝ)+W ≤|T| → |T|+W ≤(X:ℝ)^2 →
    (∫ u in -W..W, ‖characterPolynomial (fun n => (boxProduct (rangeCutoff ((3*X:ℕ):ℝ) k) j.val b n:ℂ))
      (ShortAPBoxPerronBridge.cutoff j.val b) χ (T+u)‖^2) ≤ X/(Real.log X)^A := by
  let r := (2*k)*(2*k)+2
  let p := A+J+2*r+4
  let G := 3*(4:ℝ)^(2*k)
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hn.eventually (complete_box_band p v hκ),
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop (max 200 G),
    hn.eventually_ge_atTop G,Filter.eventually_ge_atTop (2:ℕ)] with X hbox hl hGX hX
  intro q χ hq hχ hcap j b hb i hlen W T hW hpower hlo hhigh
  let l := Real.log (X:ℝ)
  let U := rangeCutoff ((3*X:ℕ):ℝ) k
  let H := scale (b i.val i.property)
  let S := (blockIndices j.val).attach.erase i
  let N := groupCutoff b S
  change max 200 G ≤ l at hl
  have hl200 : 200 ≤ l := le_of_max_le_left hl
  have hGl : G ≤ l := le_of_max_le_right hl
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hx1 : 1 ≤(X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hxp : 0 <(X:ℝ) := by linarith
  have hH : 0 < H := scale_pos _
  have hH1 : 1 ≤ H := (Real.one_le_rpow hx1 hκ.le).trans hlen
  have h3 : 1 ≤((3*X:ℕ):ℝ) := by exact_mod_cast (show 1 ≤3*X by omega)
  obtain ⟨hu,hucap⟩ := rangeCutoff_bounds h3 hk
  rw [Nat.floor_natCast] at hucap
  have hsc := choice_scale_bounds (Nat.ne_of_gt hu) hucap (mem_filter.mp hb).1 i.property
  have hscale : scale (b i.val i.property) ≤4*(X:ℝ) := hsc.2.1.trans (by push_cast; linarith)
  have hsharp (h : j.val+1 ≤ i.val) : scale (b i.val i.property) ≤ U ∧ (U:ℝ) ≤4*X :=
    ⟨hsc.2.2 (by simp [isSharp,h]), (Nat.cast_le.mpr hucap).trans (by push_cast; linarith)⟩
  have he := hbox χ hq hχ hcap U j b i hlen hscale hsharp W T hW hlo hhigh
  let coeff := (8*Real.pi)*(Real.pi+1)
  have hc : 0 ≤ coeff := by dsimp only [coeff]; positivity
  have hcl : coeff ≤ l := by
    have h := mul_le_mul (show 8*Real.pi ≤8*4 by linarith [Real.pi_le_four]) (show Real.pi+1 ≤4+1 by linarith [Real.pi_le_four])
      (by positivity) (by norm_num)
    dsimp only [coeff]; linarith
  have hcard : S.card ≤ 2*k := calc
    _ ≤ (blockIndices j.val).attach.card := card_le_card (erase_subset ..)
    _ = 2*(j.val+1) := by simp [blockIndices]
    _ ≤ _ := Nat.mul_le_mul_left 2 j.isLt
  have hlen' : H*groupLength b S = scales j.val b := by
    exact mul_prod_erase _ (fun a : ↥(blockIndices j.val) => scale (b a.val a.property)) (mem_attach _ i)
  have hprod : H*(N:ℝ) ≤ G*X := calc
    _ ≤ H*((4:ℝ)^S.card*groupLength b S) := mul_le_mul_of_nonneg_left (group_cutoff_le b S) hH.le
    _ = (4:ℝ)^S.card*scales j.val b := by rw [←hlen']; ring
    _ ≤ (4:ℝ)^(2*k)*((3*X:ℕ):ℝ) := mul_le_mul (pow_le_pow_right₀ (by norm_num) hcard) (active_box_scales hb).2
      (prod_nonneg (fun _ _ => (scale_pos _).le)) (by positivity)
    _ = _ := by dsimp only [G]; push_cast; ring
  have hNX : (N:ℝ) ≤(X:ℝ)^2 := (le_mul_of_one_le_left (Nat.cast_nonneg N) hH1).trans
    (hprod.trans ((mul_le_mul_of_nonneg_right hGX hxp.le).trans_eq (by ring)))
  have hlogN : Real.log (N:ℝ) ≤2*l := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h,Nat.cast_zero,Real.log_zero]; positivity
    · simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by exact_mod_cast h : 0 <(N:ℝ)) hNX
  have hdegree : S.card*S.card+2 ≤ r := Nat.add_le_add_right (Nat.mul_le_mul hcard hcard) 2
  have hb1 : 1+Real.log N ≤ l^2 := by nlinarith only [hlogN,hl200,sq_nonneg (l-2)]
  have hE : (1+Real.log N)^(S.card*S.card+2) ≤ l^(2*r) := calc
    _ ≤ (l^2)^(S.card*S.card+2) := pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg N]) hb1 _
    _ ≤ (l^2)^r := pow_le_pow_right₀ (one_le_pow₀ hl1) hdegree
    _ = _ := (pow_mul ..).symm
  have hwidth : H*((q:ℝ)^2*W+N) ≤ (X:ℝ)*l^(J+2) := by
    have hstep : l ≤ l^(J+1) := by simpa only [pow_one] using pow_le_pow_right₀ hl1 (show 1 ≤ J+1 by omega)
    have hJ : l^J ≤ l^(J+1) := pow_le_pow_right₀ hl1 (Nat.le_succ J)
    change H*(q:ℝ)^2*W ≤(X:ℝ)*l^J at hpower
    have hh := hprod.trans (mul_le_mul_of_nonneg_right hGl hxp.le)
    have hlast : 2*l^(J+1) ≤ l^(J+2) := by rw [pow_succ l (J+1)]; linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ l by linarith) (pow_nonneg hlp.le (J+1))]
    linarith only [hpower,hh,mul_le_mul_of_nonneg_left hstep hxp.le,mul_le_mul_of_nonneg_left hJ hxp.le,
      mul_le_mul_of_nonneg_left hlast hxp.le]
  apply he.trans
  calc _ = coeff*(H*((q:ℝ)^2*W+N))*(1+Real.log N)^(S.card*S.card+2)/l^(2*p) := by ring
       _ ≤ l*((X:ℝ)*l^(J+2))*l^(2*r)/l^(2*p) := by
         apply div_le_div_of_nonneg_right _ (pow_nonneg hlp.le _)
         gcongr
       _ ≤ _ := by
         apply (div_le_div_iff₀ (pow_pos hlp _) (pow_pos hlp _)).mpr
         calc _ = (X:ℝ)*l^(1+(J+2)+2*r+A) := by simp only [pow_add,pow_one]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by dsimp only [p]; omega)) hxp.le

private theorem one_of_two_scales {ι : Type*} [DecidableEq ι] {I : Finset ι} (s : ι→ℝ) (hmin : ∀ e∈I, 1/2 ≤ s e)
    {R : ℝ} (hR : 0 < R) (hprod : (2:ℝ)^I.card*(∏ e∈I,s e) ≤ R^2) {i j : ι} (hi : i∈I) (hj : j∈I) (hne : i≠j) :
    s i ≤ R ∨ s j ≤ R := by
  by_contra! h
  have hsub : ({i,j}:Finset ι) ⊆ I := by intro e he; rcases mem_insert.mp he with rfl | he; exact hi; exact (mem_singleton.mp he) ▸ hj
  have hbase (e : ι) (he : e∈I) : 1 ≤2*s e := by linarith [hmin e he]
  have hb : s i*s j ≤ (2:ℝ)^I.card*(∏ e∈I,s e) := calc
    _ ≤ (2*s i)*(2*s j) := by nlinarith [mul_nonneg (hR.trans h.1).le (hR.trans h.2).le]
    _ = ∏ e∈({i,j}:Finset ι),(2*s e) := by simp [hne]
    _ ≤ ∏ e∈I,(2*s e) := prod_le_prod_of_subset_of_one_le₀ hsub (fun e he => zero_le_one.trans (hbase e (hsub he)))
      (fun e he _ => hbase e he)
    _ = _ := by rw [prod_mul_distrib,prod_const]
  have hlt : R^2 < s i*s j := by
    rw [sq]
    exact (mul_lt_mul_of_pos_left h.2 hR).trans_le (mul_le_mul_of_nonneg_right h.1.le (hR.trans h.2).le)
  exact (not_lt_of_ge (hb.trans hprod)) hlt

/-- In the actual square-root windows, two polynomial-size slots suffice for the high-band saving. -/
theorem two_slot_band (A v b J k : ℕ) (hk : 0 < k) {κ : ℝ} (hκ : 0 <κ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ, RootScale b X H → ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      0 < q → χ∈ShortAP.primitiveChars q → (q:ℝ) ≤2*(Real.log X)^v → ∀ j : Fin k,
      ∀ d∈activeChoices (3*X) (rangeCutoff ((3*X:ℕ):ℝ) k) j.val X (3*X:ℕ),
      ∀ i i' : ↥(blockIndices j.val), i≠i' → (X:ℝ)^κ ≤ scale (d i.val i.property) → (X:ℝ)^κ ≤ scale (d i'.val i'.property) →
      ∀ W T : ℝ, 1 ≤ W → W ≤(X:ℝ)/H*(Real.log X)^J → (X:ℝ)^(99/200:ℝ)+W ≤|T| → |T|+W ≤(X:ℝ)^2 →
      (∫ u in -W..W, ‖characterPolynomial (fun n => (boxProduct (rangeCutoff ((3*X:ℕ):ℝ) k) j.val d n:ℂ))
        (ShortAPBoxPerronBridge.cutoff j.val d) χ (T+u)‖^2) ≤ X/(Real.log X)^A := by
  let F := v*2+J+b+2
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [box_band_saving A v k F hk hκ,(Real.tendsto_log_atTop.comp hn).eventually_ge_atTop (max 4 (3*(2:ℝ)^(2*k))),
    Filter.eventually_ge_atTop (2:ℕ)] with X hband hlog hX
  intro H hroot q χ hq hχ hcap j d hd i i' hneq hi hi' W T hW hbandwidth hlo hhi
  let l := Real.log (X:ℝ)
  let I := (blockIndices j.val).attach
  let s := fun i : ↥(blockIndices j.val) => scale (d i.val i.property)
  have hl4 : 4 ≤ l := le_of_max_le_left hlog
  have hC : 3*(2:ℝ)^(2*k) ≤ l := le_of_max_le_right hlog
  have hlp : 0 < l := by linarith
  have hx : 0 <(X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hr : 0 < Real.sqrt (X:ℝ) := Real.sqrt_pos.mpr hx
  have hH : 0 <(H:ℝ) := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hlp.le b)
    exact (not_le_of_gt hr) (hroot.1.trans hh)
  have hcard : I.card ≤2*k := by simpa only [I,card_attach,blockIndices,card_range] using Nat.mul_le_mul_left 2 j.isLt
  have hprod : (2:ℝ)^I.card*(∏ e∈I,s e) ≤ (Real.sqrt X*l)^2 := calc
    _ ≤ (2:ℝ)^(2*k)*((3*X:ℕ):ℝ) := mul_le_mul (pow_le_pow_right₀ (by norm_num) hcard) (active_box_scales hd).2
      (prod_nonneg (fun _ _ => (scale_pos _).le)) (by positivity)
    _ = (3*(2:ℝ)^(2*k))*(X:ℝ) := by push_cast; ring
    _ ≤ l*(X:ℝ) := mul_le_mul_of_nonneg_right hC hx.le
    _ ≤ _ := by
      rw [mul_pow,Real.sq_sqrt hx.le]
      have hls : l≤l^2 := by nlinarith only [hl4,sq_nonneg (l-1)]
      linarith only [mul_le_mul_of_nonneg_right hls hx.le]
  have hchoice := one_of_two_scales s (fun _ _ => one_half_le_scale _) (mul_pos hr hlp) hprod
    (mem_attach _ i) (mem_attach _ i') hneq
  obtain ⟨a,ha,ha'⟩ : ∃ a : ↥(blockIndices j.val), (X:ℝ)^κ ≤ s a ∧ s a ≤ Real.sqrt X*l := by
    rcases hchoice with h | h
    · exact ⟨i,hi,h⟩
    · exact ⟨i',hi',h⟩
  apply hband χ hq hχ hcap j d hd a ha W T hW _ hlo hhi
  have hsqr : Real.sqrt X/(H:ℝ) ≤ l^b := (div_le_iff₀ hH).mpr (by linarith only [hroot.1])
  calc
    _ ≤ (Real.sqrt X*l)*(2*l^v)^2*((X:ℝ)/H*l^J) := mul_le_mul
      (mul_le_mul ha' (pow_le_pow_left₀ (Nat.cast_nonneg q) hcap 2) (sq_nonneg _) (by positivity))
      hbandwidth (by linarith) (by positivity)
    _ = ((X:ℝ)*l*(2*l^v)^2*l^J)*(Real.sqrt X/H) := by ring
    _ ≤ ((X:ℝ)*l*(2*l^v)^2*l^J)*l^b := mul_le_mul_of_nonneg_left hsqr (by positivity)
    _ ≤ _ := calc _ = 4*((X:ℝ)*l^(v*2+J+b+1)) := by simp only [pow_add,pow_mul,pow_one]; ring
                  _ ≤ l*((X:ℝ)*l^(v*2+J+b+1)) := mul_le_mul_of_nonneg_right hl4 (by positivity)
                  _ = _ := by change _ = (X:ℝ)*l^F; dsimp only [F]; rw [pow_succ l (v*2+J+b+1)]; ring

private theorem multiplier_small {η : ℝ} (hη : 0 ≤η) (t : ℝ) : ‖multiplier η t‖≤η := by
  let z := ShortAPExceptionalAmplitude.point t
  have hz : z.re=1/2 := ShortAPExceptionalAmplitude.point_re t
  have he := integral_cpow (a:=(1:ℝ)) (b:=1+η) (r:=z-1) (Or.inl (by simp only [Complex.sub_re,Complex.one_re,hz]; norm_num))
  rw [sub_add_cancel,Complex.ofReal_one,Complex.one_cpow] at he
  change ‖(((((1+η:ℝ):ℂ)^z)-1)/z)‖≤η
  rw [←he]
  have hle : (1:ℝ) ≤1+η := by linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(1:ℝ)) (b:=1+η) (f:=fun s : ℝ => (s:ℂ)^(z-1)) (C:=1)
    (fun s hs => by
      rw [Set.uIoc_of_le hle] at hs
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hs.1),Complex.sub_re,Complex.one_re,hz]
      exact (Real.rpow_le_rpow_of_exponent_le hs.1.le (by norm_num : (1/2:ℝ)-1 ≤0)).trans_eq (Real.rpow_zero _))
  simpa only [add_sub_cancel_left,abs_of_nonneg hη,one_mul] using h

private theorem twisted_char_polynomial {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (c : ℕ→ℂ) (T u : ℝ) :
    polynomial (Icc 1 N) (fun n => (c n*LogTwist.weight T n)*χ (n:ZMod q)) u = characterPolynomial c N χ (u-T) := by
  calc _ = polynomial (Icc 1 N) (fun n => (c n*χ (n:ZMod q))*LogTwist.weight T n) u := by
         unfold polynomial
         apply sum_congr rfl
         intro n _
         dsimp only; ring
       _ = _ := shifted_polynomial _ (fun n hn => (mem_Icc.mp hn).1) _ _ _

/-- The full omitted Mellin tail is uniform in the height of the given logarithmic twist. -/
theorem shifted_tail {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ∈ShortAP.primitiveChars q) (hq : 1 ≤ q)
    (N : ℕ) (c : ℕ→ℂ) (T : ℝ) {η W : ℝ} (hW : 1 ≤ W) (hη : 0 ≤η) (hη1 : η ≤1) :
    (∫ u in (Set.Icc (-W) W)ᶜ, ‖characterPolynomial c N χ (u-T)*multiplier η u‖^2) ≤
      (8*Real.pi)*(Real.pi+1)*(36*(q:ℝ)^2/W+12*(N:ℝ)/W^2)*∑ n∈Icc 1 N, ‖c n‖^2/(n:ℝ) := by
  let f := fun n => c n*LogTwist.weight T n
  let tail := fun r : ShortAP.CharIndex => ∫ u in (Set.Icc (-W) W)ᶜ,
    ‖polynomial (Icc 1 N) (fun n => f n*r.2 (n:ZMod r.1)) u*multiplier η u‖^2
  have hmem : (⟨q,χ⟩:ShortAP.CharIndex)∈ShortAP.primitiveFamily q := mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq,le_rfl⟩,hχ⟩
  have h := (single_le_sum (fun r _ => (integral_nonneg fun u => sq_nonneg _ : 0 ≤ tail r)) hmem).trans
    (ShortAPWindowTail.primitive_frequency_tail N q f hq hW hη hη1)
  change (∫ u in (Set.Icc (-W) W)ᶜ, ‖polynomial (Icc 1 N) (fun n => (c n*LogTwist.weight T n)*χ (n:ZMod q)) u*multiplier η u‖^2) ≤ _ at h
  simp_rw [twisted_char_polynomial] at h
  have hun (n : ℕ) : ‖f n‖=‖c n‖ := by
    have hw : ‖LogTwist.weight T n‖=1 := LogTwist.unit _
    rw [show f n=c n*LogTwist.weight T n from rfl,norm_mul,hw,mul_one]
  simpa only [hun] using h

/-- The translated central band and the explicit tail suffice for the physical mean on multiplicative intervals. -/
theorem physical_from_central_band {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ∈ShortAP.primitiveChars q) (hq : 1 ≤ q)
    (N : ℕ) (c : ℕ→ℂ) (T : ℝ) {η W X B : ℝ} (hW : 1 ≤ W) (hη : 0 ≤η) (hη1 : η ≤1) (hX : 0 < X)
    (hband : (∫ u in -W..W, ‖characterPolynomial c N χ (u-T)‖^2) ≤ B) :
    (∫ y in Set.Icc X (4*X), ‖sharpWindow (Icc 1 N) (fun n => (c n*χ (n:ZMod q))*LogTwist.weight T n) η y‖) ≤
      (16*X*Real.sqrt X)*Real.sqrt ((1/(2*Real.pi))*(η^2*B+
        (8*Real.pi)*(Real.pi+1)*(36*(q:ℝ)^2/W+12*(N:ℝ)/W^2)*∑ n∈Icc 1 N, ‖c n‖^2/(n:ℝ))) := by
  let p := fun u => characterPolynomial c N χ (u-T)
  let f := fun u => ‖p u*multiplier η u‖^2
  have hf : Integrable f := by
    have h := integrable_frequency_energy (Icc 1 N) (fun n => (c n*LogTwist.weight T n)*χ (n:ZMod q))
      (fun n hn => (mem_Icc.mp hn).1) hη
    simpa only [f,p,twisted_char_polynomial] using h
  have hp : Continuous p := (continuous_character_polynomial c N χ).comp (continuous_id.sub continuous_const)
  have hcut : (∫ u in Set.Icc (-W) W, f u) ≤ η^2*B := by
    have hh := setIntegral_mono_on (μ:=volume) hf.integrableOn ((continuous_const : Continuous (fun _ : ℝ => η^2)).mul (hp.norm.pow 2)).integrableOn_Icc
      measurableSet_Icc (fun u (_ : u∈Set.Icc (-W) W) => by
        change ‖p u*multiplier η u‖^2 ≤η^2*‖p u‖^2
        rw [norm_mul,mul_pow,mul_comm (‖p u‖^2)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (multiplier_small hη u) 2) (sq_nonneg _))
    change (∫ u in Set.Icc (-W) W, f u) ≤ ∫ u in Set.Icc (-W) W, η^2*‖p u‖^2 at hh
    rw [MeasureTheory.integral_const_mul] at hh
    have hIcc : (∫ u in Set.Icc (-W) W, ‖p u‖^2) ≤ B := by
      simpa only [p,intervalIntegral.integral_of_le (by linarith : -W ≤ W),integral_Icc_eq_integral_Ioc] using hband
    exact hh.trans (mul_le_mul_of_nonneg_left hIcc (sq_nonneg η))
  apply (sharp_twist_mean _ (fun n hn => (mem_Icc.mp hn).1) _ T hη hX).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∫ u : ℝ, f u) ≤ _
  rw [←integral_add_compl (s:=Set.Icc (-W) W) measurableSet_Icc hf]
  exact add_le_add hcut (shifted_tail χ hχ hq N c T hW hη hη1)

private theorem complex_coeff_product {ι : Type*} (S : Finset ι) (f : ι→ArithmeticFunction ℝ) :
    ShortAPSmoothedFactor.complexCoeffs (∏ i∈S,f i)=∏ i∈S,ShortAPSmoothedFactor.complexCoeffs (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext n; by_cases h : n=1 <;> simp [h]
  | @insert i S hi ih =>
    simp only [prod_insert hi,←ih]
    ext n
    simp [ArithmeticFunction.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul]

private theorem full_box_size (k : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ U : ℕ, ∀ j : Fin k, ∀ b∈activeChoices (3*X) U j.val X (3*X:ℕ),
      let N := ShortAPBoxPerronBridge.cutoff j.val b
      (N:ℝ) ≤(Real.log X)*X ∧ (∑ n∈Icc 1 N, ‖(boxProduct U j.val b n:ℂ)‖^2/(n:ℝ)) ≤
        (Real.log X)^(2*((2*k)*(2*k)+2)) := by
  let G := 3*(4:ℝ)^(2*k)
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [(Real.tendsto_log_atTop.comp hn).eventually_ge_atTop (max 4 G),hn.eventually_ge_atTop G,
    Filter.eventually_ge_atTop (2:ℕ)] with X hl hGX hX
  intro U j b hb
  let I := (blockIndices j.val).attach
  let N := ShortAPBoxPerronBridge.cutoff j.val b
  let l := Real.log (X:ℝ)
  have hl4 : 4 ≤ l := le_of_max_le_left hl
  have hlG : G ≤ l := le_of_max_le_right hl
  have hx : 0 <(X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hcard : I.card ≤2*k := by simpa only [I,card_attach,blockIndices,card_range] using Nat.mul_le_mul_left 2 j.isLt
  have hlen : (N:ℝ) ≤ G*X := calc
    _ ≤ (4:ℝ)^I.card*scales j.val b := group_cutoff_le b I
    _ ≤ (4:ℝ)^(2*k)*((3*X:ℕ):ℝ) := mul_le_mul (pow_le_pow_right₀ (by norm_num) hcard)
      (active_box_scales hb).2 (prod_nonneg (fun _ _ => (scale_pos _).le)) (by positivity)
    _ = _ := by dsimp only [G]; push_cast; ring
  have hNX := hlen.trans ((mul_le_mul_of_nonneg_right hGX hx.le).trans_eq (by ring : (X:ℝ)*X=(X:ℝ)^2))
  have hlogN : Real.log (N:ℝ) ≤2*l := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h,Nat.cast_zero,Real.log_zero]; linarith
    · simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by exact_mod_cast h : 0 <(N:ℝ)) hNX
  have hcoeff (n : ℕ) : (boxProduct U j.val b n:ℂ)=groupCoefficients U b I n :=
    congrArg (fun f : ArithmeticFunction ℂ => f n) (complex_coeff_product I (fun i => boxFactor U j.val i.val (b i.val i.property)))
  refine ⟨hlen.trans (mul_le_mul_of_nonneg_right hlG hx.le),?_⟩
  change (∑ n∈Icc 1 N, ‖(boxProduct U j.val b n:ℂ)‖^2/(n:ℝ)) ≤ _
  simp_rw [hcoeff]
  apply (group_energy U b I N).trans
  have he : 1+Real.log N ≤ l^2 := by nlinarith only [hlogN,hl4,sq_nonneg (l-2)]
  calc _ ≤ (l^2)^(I.card*I.card+2) := pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg N]) he _
       _ ≤ (l^2)^((2*k)*(2*k)+2) := pow_le_pow_right₀ (one_le_pow₀ (by linarith : 1 ≤ l)) (Nat.add_le_add_right (Nat.mul_le_mul hcard hcard) _)
       _ = _ := (pow_mul ..).symm

private theorem physical_budget {X H D W η q N E : ℝ} (hx : 0 < X) (hh : 1 ≤ H) (hd : 10000 ≤ D)
    (hw : W=X/H*D^8) (hη : 0 ≤η) (hηH : η ≤ H/X) (hq : q^2 ≤ D) (hN0 : 0 ≤ N) (hN : N ≤ D*X) (hE : 0 ≤ E) (hED : E ≤ D) :
    16*X*Real.sqrt X*Real.sqrt ((1/(2*Real.pi))*(η^2*(X/D^4)+
      (8*Real.pi)*(Real.pi+1)*(36*q^2/W+12*N/W^2)*E)) ≤ X*H/D := by
  have hp : 0 < H := by linarith
  have hdp : 0 < D := by linarith
  have hd1 : 1 ≤ D := by linarith
  have hWp : 0 < W := by rw [hw]; positivity
  let a := H^2/(X*D^4)
  let e := H^2/(X*D^7)
  have hae : 0 ≤ a := by dsimp only [a]; positivity
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hone : η^2*(X/D^4) ≤ a := calc
    _ ≤ (H/X)^2*(X/D^4) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη hηH 2) (by positivity)
    _ = _ := by dsimp only [a]; field_simp
  have hqW : q^2/W ≤ e := calc
    _ ≤ D/W := div_le_div_of_nonneg_right hq hWp.le
    _ = H/(X*D^7) := by rw [hw]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hh)] : H ≤ H^2) (by positivity)
  have hnW : N/W^2 ≤ e := calc
    _ ≤ (D*X)/W^2 := div_le_div_of_nonneg_right hN (sq_nonneg _)
    _ = H^2/(X*D^15) := by rw [hw]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd1 (by norm_num : 7 ≤15)) hx.le)
  have hcost : 0 ≤(8*Real.pi)*(Real.pi+1) := by positivity
  have hcost' : (8*Real.pi)*(Real.pi+1) ≤160 := by
    have h := mul_le_mul (show 8*Real.pi ≤8*4 by linarith [Real.pi_le_four]) (show Real.pi+1 ≤4+1 by linarith [Real.pi_le_four]) (by positivity) (by norm_num)
    linarith
  have hmass : (8*Real.pi)*(Real.pi+1)*(36*q^2/W+12*N/W^2)*E ≤ a := calc
    _ ≤ 160*(48*e)*D := mul_le_mul (mul_le_mul hcost' (by
            calc _ = 36*(q^2/W)+12*(N/W^2) := by ring
                 _ ≤ 48*e := by linarith only [hqW,hnW]) (by positivity) (by norm_num)) hED hE (by positivity)
    _ = a*(7680/D^2) := by dsimp only [a,e]; field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right hae ((div_le_one (sq_pos_of_pos hdp)).mpr (by nlinarith [sq_nonneg (D-1)]))
  have hfactor : 1/(2*Real.pi) ≤1 := (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
  have htotal : (1/(2*Real.pi))*(η^2*(X/D^4)+(8*Real.pi)*(Real.pi+1)*(36*q^2/W+12*N/W^2)*E) ≤ 2*a :=
    (mul_le_of_le_one_left (by positivity) hfactor).trans (by linarith only [hone,hmass])
  have hsr : 0 < Real.sqrt X := Real.sqrt_pos.mpr hx
  have hbound : Real.sqrt (2*a) ≤ 2*H/(Real.sqrt X*D^2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,mul_pow (Real.sqrt X),Real.sq_sqrt hx.le]
    dsimp only [a]; field_simp; nlinarith only [sq_nonneg H]
  calc _ ≤ (16*X*Real.sqrt X)*(2*H/(Real.sqrt X*D^2)) := mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt htotal).trans hbound) (by positivity)
       _ = (X*H/D)*(32/D) := by field_simp; ring
       _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hdp).mpr (by linarith))

/-- High logarithmic twists have arbitrary mean savings on multiplicative windows for every box with two long slots. -/
theorem two_slot_physical (A v b k : ℕ) (hk : 0 < k) {κ : ℝ} (hκ : 0 <κ) :
    ∃ J : ℕ, ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ, RootScale b X H → H ≤ X →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q), 0 < q → χ∈ShortAP.primitiveChars q → (q:ℝ) ≤2*(Real.log X)^v →
    ∀ j : Fin k, ∀ d∈activeChoices (3*X) (rangeCutoff ((3*X:ℕ):ℝ) k) j.val X (3*X:ℕ),
    ∀ i i' : ↥(blockIndices j.val), i≠i' → (X:ℝ)^κ ≤ scale (d i.val i.property) → (X:ℝ)^κ ≤ scale (d i'.val i'.property) →
    ∀ T η : ℝ, 0 ≤η → η ≤(H:ℝ)/X → let W := (X:ℝ)/H*(Real.log X)^J
    2*W ≤|T| → |T|+W ≤(X:ℝ)^2 →
    let U := rangeCutoff ((3*X:ℕ):ℝ) k
    let N := ShortAPBoxPerronBridge.cutoff j.val d
    (∫ y in Set.Icc (X:ℝ) (4*X), ‖sharpWindow (Icc 1 N)
      (fun n => ((boxProduct U j.val d n:ℂ)*χ (n:ZMod q))*LogTwist.weight T n) η y‖) ≤ X*H/(Real.log X)^A := by
  let K := A+2*v+2*((2*k)*(2*k)+2)+4
  let J := K*8
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  refine ⟨J,?_⟩
  filter_upwards [two_slot_band (K*4) v b J k hk hκ,full_box_size k,
    hn.eventually (ThinBoundary.eventual_log_power b (1/200) 1 (by norm_num)),
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 10000,Filter.eventually_ge_atTop (2:ℕ)]
    with X hband hfull hg hl hX
  intro H hr hHX q χ hq hχ hqcap j d hd i i' hne h₁ h₂ T η hη hηmax
  let l := Real.log (X:ℝ)
  let D := l^K
  let W := (X:ℝ)/H*l^J
  let U := rangeCutoff ((3*X:ℕ):ℝ) k
  let N := ShortAPBoxPerronBridge.cutoff j.val d
  let c := fun n : ℕ => (boxProduct U j.val d n:ℂ)
  dsimp only
  intro hT hhi
  change 2*W ≤|T| at hT
  change |T|+W ≤(X:ℝ)^2 at hhi
  change 10000 ≤ l at hl
  have hxp : 0 <(X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl1 : 1 ≤ l := by linarith
  have hlp : 0 < l := by linarith
  have hHp : 0 <(H:ℝ) := by
    by_contra! h
    exact (not_le_of_gt (Real.sqrt_pos.mpr hxp)) (hr.1.trans (mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hlp.le _)))
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast (show 0 < H by exact_mod_cast hHp)
  have hD : 10000 ≤ D := hl.trans (by simpa only [pow_one] using pow_le_pow_right₀ hl1 (by dsimp only [K]; omega : 1 ≤ K))
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le ((one_le_div hHp).mpr (Nat.cast_le.mpr hHX)) (one_le_pow₀ hl1)
  have hη1 := hηmax.trans ((div_le_one hxp).mpr (Nat.cast_le.mpr hHX))
  have hlow : (X:ℝ)^(99/200:ℝ) ≤ W := by
    change _ ≤(X:ℝ)/H*l^J
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl1))
    apply (le_div_iff₀ hHp).mpr
    have hlog : l^b ≤ (X:ℝ)^(1/200:ℝ) := by simpa only [one_mul] using hg
    calc _ ≤ (X:ℝ)^(99/200:ℝ)*(Real.sqrt X*l^b) := mul_le_mul_of_nonneg_left hr.2 (by positivity)
         _ ≤ (X:ℝ)^(99/200:ℝ)*(Real.sqrt X*(X:ℝ)^(1/200:ℝ)) := by gcongr
         _ = (X:ℝ) := by rw [Real.sqrt_eq_rpow,←Real.rpow_add hxp,←Real.rpow_add hxp]; norm_num
  have hfreq := hband H hr χ hq hχ hqcap j d hd i i' hne h₁ h₂ W (-T) hW le_rfl
    (by rw [abs_neg]; linarith) (by rwa [abs_neg])
  have hcentral : (∫ u in -W..W, ‖characterPolynomial c N χ (u-T)‖^2) ≤ (X:ℝ)/D^4 := by
    simpa only [sub_eq_add_neg,add_comm (-T),D,←pow_mul] using hfreq
  obtain ⟨hN,hE⟩ := hfull U j d hd
  have hlD : l ≤ D := by simpa only [pow_one] using pow_le_pow_right₀ hl1 (by dsimp only [K]; omega : 1 ≤ K)
  have hND := hN.trans (mul_le_mul_of_nonneg_right hlD hxp.le)
  have hED := hE.trans (show l^(2*((2*k)*(2*k)+2)) ≤ D from pow_le_pow_right₀ hl1 (by dsimp only [K]; omega))
  have hqD : (q:ℝ)^2 ≤ D := calc
    _ ≤ (2*l^v)^2 := pow_le_pow_left₀ (Nat.cast_nonneg q) hqcap 2
    _ = 4*l^(v*2) := by rw [mul_pow,pow_mul]; ring
    _ ≤ l^(v*2+1) := by rw [pow_succ]; linarith only [mul_le_mul_of_nonneg_right (show 4 ≤ l by linarith) (pow_nonneg hlp.le (v*2))]
    _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega)
  have hbound := (physical_from_central_band χ hχ hq N c T hW hη hη1 hxp hcentral).trans
    (physical_budget hxp hH1 hD (by change (X:ℝ)/H*l^(K*8)=_; rw [pow_mul]) hη hηmax hqD (Nat.cast_nonneg _) hND
      (sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))) hED)
  exact hbound.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hlp _) (pow_le_pow_right₀ hl1 (by dsimp only [K]; omega : A ≤ K)))

private theorem grid_prefix {X H G x t : ℕ} (hX : 0 < X) (hH : 0 < H) (hG : 0 < G)
    (hHX : H ≤ X) (hx : x∈Ico X (2*X)) (ht : t ≤ H) :
    ∃ j ≤ G, let η := (j:ℝ)*H/(G*X)
      0 ≤ η ∧ η ≤ (H:ℝ)/X ∧ ∀ y∈Set.Icc (x:ℝ) (x+1),
      (x:ℝ)+t ≤ y*(1+η) ∧ y*(1+η) ≤ (x:ℝ)+t+(2*(H:ℝ)/G+2) := by
  have hxX := (mem_Ico.mp hx).1
  have hx2 := (mem_Ico.mp hx).2
  have hrX : 0 < (X:ℝ) := by exact_mod_cast hX
  have hrH : 0 < (H:ℝ) := by exact_mod_cast hH
  have hrG : 0 < (G:ℝ) := by exact_mod_cast hG
  have hrx : 0 < (x:ℝ) := by exact_mod_cast hX.trans_le hxX
  have htH : (t:ℝ) ≤ H := by exact_mod_cast ht
  have hxlo : (X:ℝ) ≤ x := by exact_mod_cast hxX
  have hxhi : (x:ℝ) ≤ 2*X := by exact_mod_cast hx2.le
  let v := (t:ℝ)*(G*X)/(x*H)
  let j := ⌈v⌉₊
  let η := (j:ℝ)*H/(G*X)
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hjlo : v ≤ (j:ℝ) := Nat.le_ceil _
  have hjup : (j:ℝ) ≤ v+1 := (Nat.ceil_lt_add_one hv).le
  have hvc : v ≤ G := by
    apply (div_le_iff₀ (mul_pos hrx hrH)).mpr
    have he := mul_le_mul htH hxlo (Nat.cast_nonneg X) hrH.le
    linarith only [mul_le_mul_of_nonneg_left he hrG.le]
  have hj : j ≤ G := Nat.ceil_le.mpr hvc
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  have hηcap : η ≤ (H:ℝ)/X := by
    apply (div_le_div_iff₀ (mul_pos hrG hrX) hrX).mpr
    linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j:ℝ) ≤ G) (mul_nonneg hrH.le hrX.le)]
  have hη1 := hηcap.trans ((div_le_one hrX).mpr (Nat.cast_le.mpr hHX))
  have hvx : (x:ℝ)*(v*H/(G*X))=t := by dsimp only [v]; field_simp
  have hxl : (t:ℝ) ≤ (x:ℝ)*η := by
    rw [←hvx]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hjlo hrH.le) (by positivity)) hrx.le
  have hxu : (x:ℝ)*η ≤ t+2*(H:ℝ)/G := calc
    _ ≤ (x:ℝ)*((v+1)*H/(G*X)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hjup hrH.le) (by positivity)) hrx.le
    _ = (t:ℝ)+(x:ℝ)*(H/(G*X)) := by rw [←hvx]; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hxhi (by positivity : 0 ≤ (H:ℝ)/(G*X))
      have he : (2*(X:ℝ))*(H/(G*X))=2*H/G := by field_simp
      linarith only [h,he]
  refine ⟨j,hj,hη,hηcap,?_⟩
  intro y hy
  have hleft := mul_le_mul_of_nonneg_right hy.1 (show 0 ≤ 1+η by positivity)
  have hright := mul_le_mul_of_nonneg_right hy.2 (show 0 ≤ 1+η by positivity)
  constructor <;> linarith only [hleft,hright,hη1,hxl,hxu]

private theorem prefix_near_sharp {x t D : ℕ} (S : Finset ℕ) (c : ℕ→ℂ) {η y K : ℝ} (hK : 0 < K)
    (hy : y∈Set.Icc (x:ℝ) (x+1)) (hlo : (x:ℝ)+t ≤ y*(1+η)) (hhi : y*(1+η) ≤ (x:ℝ)+t+D) :
    ‖∑ n∈S.filter (fun n => n∈Ioc x (x+t)),c n‖ ≤ ‖sharpWindow S c η y‖+
      (D+1:ℕ)*K+(∑ n∈S.filter (fun n => n∈Ioc x (x+t+D)),‖c n‖^2)/K := by
  let A := S.filter (fun n => n∈Ioc x (x+t))
  let B := S.filter (fun n : ℕ => y < (n:ℝ) ∧ (n:ℝ) ≤ y*(1+η))
  let P := A \ B
  let R := B \ A
  let E := S.filter (fun n => n∈Ioc x (x+t+D))
  have hP : P ⊆ {x+1} := by
    intro n hn
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hn
    obtain ⟨hs,hl⟩ := mem_filter.mp ha
    obtain ⟨hxn,hnx⟩ := mem_Ioc.mp hl
    have htop : (n:ℝ) ≤ y*(1+η) := by exact (show (n:ℝ) ≤ (x:ℝ)+t by exact_mod_cast hnx).trans hlo
    have hny : (n:ℝ) ≤ y := le_of_not_gt (fun h => hb (mem_filter.mpr ⟨hs,h,htop⟩))
    have hnle : n ≤ x+1 := by exact_mod_cast hny.trans hy.2
    exact mem_singleton.mpr (by omega)
  have hR : R ⊆ Ioc (x+t) (x+t+D) := by
    intro n hn
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hn
    obtain ⟨hs,hy',hn'⟩ := mem_filter.mp hb
    have hxn : x < n := by exact_mod_cast hy.1.trans_lt hy'
    have htop : n ≤ x+t+D := by exact_mod_cast hn'.trans hhi
    exact mem_Ioc.mpr ⟨lt_of_not_ge (fun h => ha (mem_filter.mpr ⟨hs,mem_Ioc.mpr ⟨hxn,h⟩⟩)),htop⟩
  have hPc : P.card ≤ 1 := (card_le_card hP).trans_eq (card_singleton _)
  have hRc : R.card ≤ D := by simpa only [Nat.card_Ioc,Nat.add_sub_cancel_left] using card_le_card hR
  have hdis : Disjoint P R := disjoint_left.mpr (fun n hn h => (mem_sdiff.mp hn).2 (mem_sdiff.mp h).1)
  have hsub : P ∪ R ⊆ E := by
    intro n hn
    rcases mem_union.mp hn with hp | hr
    · obtain ⟨hs,h⟩ := mem_filter.mp (mem_sdiff.mp hp).1
      exact mem_filter.mpr ⟨hs,mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,by have := (mem_Ioc.mp h).2; omega⟩⟩
    · have h := mem_Ioc.mp (hR hr)
      have hb := mem_filter.mp (mem_sdiff.mp hr).1
      exact mem_filter.mpr ⟨hb.1,mem_Ioc.mpr ⟨by omega,h.2⟩⟩
  have he : (∑ n∈A,c n)-(∑ n∈B,c n)=(∑ n∈P,c n)-(∑ n∈R,c n) := by
    have h₁ := sum_sdiff (f:=c) (inter_subset_left (s₁:=A) (s₂:=B))
    have h₂ := sum_sdiff (f:=c) (inter_subset_right (s₁:=A) (s₂:=B))
    have e₁ : A \ (A ∩ B)=P := by ext n; simp [P]
    have e₂ : B \ (A ∩ B)=R := by ext n; simp [R]
    rw [e₁] at h₁
    rw [e₂] at h₂
    rw [←h₁,←h₂]; abel
  have hdiff : ‖(∑ n∈A,c n)-(∑ n∈B,c n)‖ ≤ ∑ n∈P ∪ R,‖c n‖ := by
    rw [he,sum_union hdis]
    exact (norm_sub_le ..).trans (add_le_add (norm_sum_le ..) (norm_sum_le ..))
  have hcap : (∑ n∈P ∪ R,‖c n‖) ≤ (D+1:ℕ)*K+(∑ n∈E,‖c n‖^2)/K := calc
    _ ≤ ∑ n∈P ∪ R,(K+‖c n‖^2/K) := sum_le_sum (fun n _ => by
          have he : (‖c n‖-K)*K ≤ ‖c n‖^2 := by nlinarith only [sq_nonneg (‖c n‖-K),mul_nonneg (norm_nonneg (c n)) hK.le]
          linarith only [(le_div_iff₀ hK).mpr he])
    _ = ((P ∪ R).card:ℝ)*K+(∑ n∈P ∪ R,‖c n‖^2)/K := by rw [sum_add_distrib,sum_div]; simp
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by rw [card_union_of_disjoint hdis]; omega)) hK.le)
        (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sq_nonneg _)) hK.le)
  change ‖∑ n∈A,c n‖ ≤ ‖∑ n∈B,c n‖+(D+1:ℕ)*K+(∑ n∈E,‖c n‖^2)/K
  linarith only [norm_le_norm_sub_add (∑ n∈A,c n) (∑ n∈B,c n),hdiff,hcap]

private theorem sharp_grid_integrable (S : Finset ℕ) (c : ℕ→ℂ) (η u v : ℝ) :
    IntegrableOn (fun y => ‖sharpWindow S c η y‖) (Set.Icc u v) := by
  have h : IntegrableOn (sharpWindow S c η) (Set.Icc u v) := by
    change IntegrableOn (fun y => sharpWindow S c η y) _
    simp_rw [sharpWindow,Finset.sum_filter]
    apply integrable_finsetSum
    intro n _
    let P := {y : ℝ | y < (n:ℝ) ∧ (n:ℝ) ≤ y*(1+η)}
    have hp : MeasurableSet P := (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.mul_const _))
    have hi : IntegrableOn (P.indicator (fun _ => c n)) (Set.Icc u v) := (integrableOn_const measure_Icc_lt_top.ne).indicator hp
    exact hi.congr (ae_of_all _ (fun y => by
      change P.indicator (fun _ => c n) y=(if y < (n:ℝ) ∧ (n:ℝ) ≤ y*(1+η) then c n else 0)
      by_cases hy : y < (n:ℝ) ∧ (n:ℝ) ≤ y*(1+η)
      · rw [Set.indicator_of_mem (show y∈P from hy),ite_eq_left hy]
      · rw [Set.indicator_of_notMem (show y∉P from hy),ite_eq_right hy]))
  exact h.norm

private theorem sum_local_energy (S I : Finset ℕ) (c : ℕ→ℂ) (L : ℕ) :
    (∑ x∈I,∑ n∈S.filter (fun n => n∈Ioc x (x+L)),‖c n‖^2) ≤ (L:ℝ)*∑ n∈S,‖c n‖^2 := by
  have col (n : ℕ) : (I.filter (fun x => n∈Ioc x (x+L))).card ≤ L := by
    have hs : I.filter (fun x => n∈Ioc x (x+L)) ⊆ Ico (n-L) n := by
      intro x hx
      have h := mem_Ioc.mp (mem_filter.mp hx).2
      exact mem_Ico.mpr ⟨by omega,h.1⟩
    have he := card_le_card hs
    rw [Nat.card_Ico] at he
    omega
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro n _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (col n)) (sq_nonneg _)

/-- A finite multiplicative mesh controls arbitrary, separately chosen additive prefixes at integer starts. -/
theorem additive_prefix_mean {X H G D : ℕ} (hX : 0 < X) (hH : 0 < H) (hG : 0 < G) (hHX : H ≤ X)
    (hD : 2*(H:ℝ)/G+2 ≤ D) (S : Finset ℕ) (c : ℕ→ℂ) {K V : ℝ} (hK : 0 < K)
    (hmean : ∀ η : ℝ, 0 ≤ η → η ≤ (H:ℝ)/X → (∫ y in Set.Icc (X:ℝ) (4*X), ‖sharpWindow S c η y‖) ≤ V)
    (t : ℕ→ℕ) (ht : ∀ x∈Ico X (2*X), t x ≤ H) :
    (∑ x∈Ico X (2*X), ‖∑ n∈S.filter (fun n => n∈Ioc x (x+t x)),c n‖) ≤
      (G+1:ℕ)*V+(X:ℝ)*(D+1:ℕ)*K+(H+D:ℕ)*(∑ n∈S,‖c n‖^2)/K := by
  let I := Ico X (2*X)
  let J := range (G+1)
  let η := fun j : ℕ => (j:ℝ)*H/(G*X)
  let F := fun y : ℝ => ∑ j∈J,‖sharpWindow S c (η j) y‖
  let b := fun x : ℕ => ‖∑ n∈S.filter (fun n => n∈Ioc x (x+t x)),c n‖
  let e := fun x : ℕ => ∑ n∈S.filter (fun n => n∈Ioc x (x+(H+D))),‖c n‖^2
  have hi : I.card=X := by dsimp only [I]; rw [Nat.card_Ico]; omega
  have hF (u v : ℝ) : IntegrableOn F (Set.Icc u v) :=
    integrable_finsetSum J (fun j _ => sharp_grid_integrable S c (η j) u v)
  have hFpos (y : ℝ) : 0 ≤ F y := sum_nonneg (fun j _ => norm_nonneg _)
  have hbound (x : ℕ) (hx : x∈I) (y : ℝ) (hy : y∈Set.Icc (x:ℝ) (x+1)) :
      b x-((D+1:ℕ)*K+e x/K) ≤ F y := by
    obtain ⟨j,hj,_,_,hgrid⟩ := grid_prefix hX hH hG hHX hx (ht x hx)
    obtain ⟨hl,hu⟩ := hgrid y hy
    have hcmp := prefix_near_sharp (x:=x) (t:=t x) (D:=D) S c (η:=η j) hK hy hl (hu.trans (by linarith only [hD]))
    have hsub : S.filter (fun n => n∈Ioc x (x+t x+D)) ⊆ S.filter (fun n => n∈Ioc x (x+(H+D))) := by
      intro n hn
      obtain ⟨hs,h'⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hs,mem_Ioc.mpr ⟨(mem_Ioc.mp h').1,by have := (mem_Ioc.mp h').2; have := ht x hx; omega⟩⟩
    have he : (∑ n∈S.filter (fun n => n∈Ioc x (x+t x+D)),‖c n‖^2)/K ≤ e x/K :=
      div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sq_nonneg _)) hK.le
    have hterm : ‖sharpWindow S c (η j) y‖ ≤ F y :=
      single_le_sum (fun n _ => norm_nonneg (sharpWindow S c (η n) y)) (mem_range.mpr (Nat.lt_succ_of_le hj))
    change b x ≤ ‖sharpWindow S c (η j) y‖+_+_ at hcmp
    linarith only [he,hterm,hcmp]
  have hcell (x : ℕ) (hx : x∈I) : b x ≤ (∫ y in (x:ℝ)..((x+1:ℕ):ℝ), F y)+((D+1:ℕ)*K+e x/K) := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) (show (x:ℝ) ≤ x+1 by linarith)
      (f:=fun _ : ℝ => b x-((D+1:ℕ)*K+e x/K)) (g:=F) intervalIntegrable_const
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : (x:ℝ) ≤ x+1)).mpr (hF _ _)) (hbound x hx)
    rw [intervalIntegral.integral_const] at h
    simp only [add_sub_cancel_left,one_smul] at h
    push_cast at h ⊢
    linarith only [h]
  have hjoin : (∑ x∈I,∫ y in (x:ℝ)..((x+1:ℕ):ℝ), F y) = ∫ y in Set.Icc (X:ℝ) ((2*X:ℕ):ℝ), F y := by
    have h := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ:=volume) (f:=F) (a:=fun x : ℕ => (x:ℝ)) (show X ≤ 2*X by omega)
      (fun x _ => (intervalIntegrable_iff_integrableOn_Icc_of_le (show (x:ℝ) ≤ ((x+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ x)).mpr (hF _ _))
    simpa only [intervalIntegral.integral_of_le (show (X:ℝ) ≤ ((2*X:ℕ):ℝ) by exact_mod_cast (show X ≤ 2*X by omega)),integral_Icc_eq_integral_Ioc] using h
  have htotal : (∫ y in Set.Icc (X:ℝ) ((2*X:ℕ):ℝ), F y) ≤ (G+1:ℕ)*V := calc
    _ ≤ ∫ y in Set.Icc (X:ℝ) (4*X), F y := setIntegral_mono_set (hF _ _) (ae_of_all _ hFpos)
        (Filter.Eventually.of_forall (fun y (hy : y∈Set.Icc (X:ℝ) ((2*X:ℕ):ℝ)) => ⟨hy.1,hy.2.trans (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) X])⟩))
    _ = ∑ j∈J,∫ y in Set.Icc (X:ℝ) (4*X), ‖sharpWindow S c (η j) y‖ :=
        integral_finsetSum _ (fun j _ => sharp_grid_integrable S c _ _ _)
    _ ≤ ∑ _j∈J,V := sum_le_sum (fun j hj => by
        have hjG : j ≤ G := Nat.le_of_lt_succ (mem_range.mp hj)
        apply hmean (η j) (by dsimp only [η]; positivity)
        have hXr : 0 < (X:ℝ) := by exact_mod_cast hX
        have hGr : 0 < (G:ℝ) := by exact_mod_cast hG
        apply (div_le_div_iff₀ (mul_pos hGr hXr) hXr).mpr
        linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjG : (j:ℝ) ≤ G) (mul_nonneg (Nat.cast_nonneg H) hXr.le)])
    _ = _ := by simp only [J,sum_const,card_range,nsmul_eq_mul]
  have hsum := sum_le_sum hcell
  change (∑ x∈I,b x) ≤ _
  simp only [sum_add_distrib,sum_const,hi,nsmul_eq_mul,hjoin,←sum_div] at hsum
  have he := div_le_div_of_nonneg_right (sum_local_energy S I c (H+D)) hK.le
  change (∑ x∈I,e x)/K ≤ _ at he
  linarith only [hsum,he,htotal]

private theorem additive_mesh_saving {X H : ℕ} (hX : 0 < X) (hH : 0 < H) (hHX : H ≤ X)
    {P : ℝ} (hP : 32 ≤ P) (hPH : 2*P^5 ≤ H) (S : Finset ℕ) (c : ℕ→ℂ)
    (he : (∑ n∈S,‖c n‖^2) ≤ X*P)
    (hmean : ∀ η : ℝ, 0 ≤ η → η ≤ (H:ℝ)/X → (∫ y in Set.Icc (X:ℝ) (4*X), ‖sharpWindow S c η y‖) ≤ X*H/P^8)
    (t : ℕ→ℕ) (ht : ∀ x∈Ico X (2*X),t x ≤ H) :
    (∑ x∈Ico X (2*X), ‖∑ n∈S.filter (fun n => n∈Ioc x (x+t x)),c n‖) ≤ X*H/P := by
  let G := ⌈P^5⌉₊
  let D := ⌈2*(H:ℝ)/G⌉₊+2
  have hp : 0 < P := by linarith
  have hp1 : 1 ≤ P := by linarith
  have hp5 : 1 ≤ P^5 := one_le_pow₀ hp1
  have hg : 0 < G := Nat.ceil_pos.mpr (pow_pos hp _)
  have hgr : 0 < (G:ℝ) := by exact_mod_cast hg
  have hgl : P^5 ≤ (G:ℝ) := Nat.le_ceil _
  have hgu : (G:ℝ) ≤ P^5+1 := (Nat.ceil_lt_add_one (pow_nonneg hp.le _)).le
  have hgH : (G:ℝ) ≤ H := by linarith only [hgu,hp5,hPH]
  have hH1 : 1 ≤ (H:ℝ)/G := (one_le_div hgr).mpr hgH
  have hD : 2*(H:ℝ)/G+2 ≤ (D:ℝ) := by
    dsimp only [D]; push_cast; linarith only [Nat.le_ceil (2*(H:ℝ)/G)]
  have hDup : (D:ℝ)+1 ≤ 6*((H:ℝ)/G) := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(H:ℝ)/G)
    dsimp only [D]; push_cast
    linarith only [h,hH1,show 2*(H:ℝ)/G=2*((H:ℝ)/G) by ring]
  have hHcap : (H:ℝ)+D ≤ 7*H := by
    have h : (H:ℝ)/G ≤ H := div_le_self (Nat.cast_nonneg H) (by exact_mod_cast hg : 1 ≤ (G:ℝ))
    linarith only [hDup,h]
  let B := (X:ℝ)*H/P^2
  have hb : 0 ≤ B := by dsimp only [B]; positivity
  have hfirst : ((G+1:ℕ):ℝ)*((X:ℝ)*H/P^8) ≤ 3*B := calc
    _ ≤ (3*P^5)*((X:ℝ)*H/P^8) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        push_cast; linarith only [hgu,hp5]
    _ = 3*B/P := by dsimp only [B]; field_simp
    _ ≤ 3*B := div_le_self (by positivity) hp1
  have hsecond : (X:ℝ)*(D+1:ℕ)*P^3 ≤ 6*B := calc
    _ ≤ (X:ℝ)*(6*((H:ℝ)/G))*P^3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by simpa only [Nat.cast_add,Nat.cast_one] using hDup) (Nat.cast_nonneg X)) (pow_nonneg hp.le _)
    _ ≤ (X:ℝ)*(6*((H:ℝ)/P^5))*P^3 := by gcongr
    _ = 6*B := by dsimp only [B]; field_simp
  have hthird : ((H+D:ℕ):ℝ)*(∑ n∈S,‖c n‖^2)/P^3 ≤ 7*B := calc
    _ ≤ ((7:ℝ)*H)*(X*P)/P^3 := div_le_div_of_nonneg_right (mul_le_mul (by simpa only [Nat.cast_add] using hHcap) he
        (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) (pow_nonneg hp.le _)
    _ = 7*B := by dsimp only [B]; field_simp
  apply (additive_prefix_mean hX hH hg hHX hD S c (K:=P^3) (pow_pos hp _) hmean t ht).trans
  have hfactor : 16*B ≤ P*B := mul_le_mul_of_nonneg_right (by linarith) hb
  have hnorm : P*B=(X:ℝ)*H/P := by dsimp only [B]; field_simp
  linarith only [hfirst,hsecond,hthird,hfactor,hnorm]

private theorem box_above_cutoff (U j : ℕ) (b : Choice j) {n : ℕ} (hn : ShortAPBoxPerronBridge.cutoff j b < n) :
    (boxProduct U j b n:ℂ)=0 := by
  let I := (blockIndices j).attach
  have he : (boxProduct U j b n:ℂ)=groupCoefficients U b I n :=
    congrArg (fun f : ArithmeticFunction ℂ => f n) (complex_coeff_product I (fun i => boxFactor U j i.val (b i.val i.property)))
  rw [he]
  exact ShortAPComplementSampling.convolution_product_support I _ _ (fun i _ =>
    ShortAPSmallConductorProduct.sampling_support U j i.val (b i.val i.property)) n hn

/-- Every two-long-factor box has high-twist mean savings for all separately chosen integer prefixes. -/
theorem two_slot_prefix (A v b k : ℕ) (hk : 0 < k) {κ : ℝ} (hκ : 0 < κ) :
    ∃ J : ℕ, ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ, RootScale b X H → H ≤ X →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q), 0 < q → χ∈ShortAP.primitiveChars q → (q:ℝ) ≤ 2*(Real.log X)^v →
    ∀ j : Fin k, ∀ d∈activeChoices (3*X) (rangeCutoff ((3*X:ℕ):ℝ) k) j.val X (3*X:ℕ),
    ∀ i i' : ↥(blockIndices j.val), i≠i' → (X:ℝ)^κ ≤ scale (d i.val i.property) → (X:ℝ)^κ ≤ scale (d i'.val i'.property) →
    ∀ T : ℝ, let W := (X:ℝ)/H*(Real.log X)^J
    2*W ≤ |T| → |T|+W ≤ (X:ℝ)^2 → ∀ t : ℕ→ℕ, (∀ x∈Ico X (2*X),t x ≤ H) →
    let U := rangeCutoff ((3*X:ℕ):ℝ) k
    (∑ x∈Ico X (2*X),‖∑ n∈Ioc x (x+t x), ((boxProduct U j.val d n:ℂ)*χ (n:ZMod q))*LogTwist.weight T n‖) ≤
      X*H/(Real.log X)^A := by
  let C := A+2*((2*k)*(2*k)+2)+2
  obtain ⟨J,hJ⟩ := two_slot_physical (C*8) v b k hk hκ
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  refine ⟨J,?_⟩
  filter_upwards [hJ,full_box_size k,hn.eventually (ThinBoundary.eventual_log_power (C*5+b) (1/2) 2 (by norm_num)),
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 32,Filter.eventually_ge_atTop (2:ℕ)] with X hband hsize hsmall hl hX
  intro H hr hHX q χ hq hχ hcap j d hd i i' hne h₁ h₂ T
  dsimp only
  intro hT hhi t ht
  let l := Real.log (X:ℝ)
  let P := l^C
  let U := rangeCutoff ((3*X:ℕ):ℝ) k
  let N := ShortAPBoxPerronBridge.cutoff j.val d
  let f := fun n : ℕ => (boxProduct U j.val d n:ℂ)
  let c := fun n : ℕ => (f n*χ (n:ZMod q))*LogTwist.weight T n
  change 32 ≤ l at hl
  have hl1 : 1 ≤ l := by linarith
  have hlp : 0 < l := by linarith
  have hx : 0 < X := by omega
  have hxr : 0 < (X:ℝ) := by exact_mod_cast hx
  have hP : 32 ≤ P := hl.trans (by simpa only [pow_one] using pow_le_pow_right₀ hl1 (by dsimp only [C]; omega : 1 ≤ C))
  have hPH : 2*P^5 ≤ (H:ℝ) := by
    apply le_of_mul_le_mul_right _ (pow_pos hlp b)
    apply le_trans _ hr.1
    simpa only [P,←Real.sqrt_eq_rpow,pow_add,pow_mul,mul_assoc] using hsmall
  have hH : 0 < H := by
    have hpos : 0 < P := by linarith
    exact_mod_cast (mul_pos (by norm_num : (0:ℝ) < 2) (pow_pos hpos 5)).trans_le hPH
  obtain ⟨hN,hE⟩ := hsize U j d hd
  have hnrm (n : ℕ) : ‖c n‖ ≤ ‖f n‖ := by
    have hw : ‖LogTwist.weight T n‖=1 := LogTwist.unit _
    simp only [c,norm_mul,hw,mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
  have hmass : (∑ n∈Icc 1 N,‖c n‖^2) ≤ X*P := calc
    _ ≤ ∑ n∈Icc 1 N,(N:ℝ)*(‖f n‖^2/n) := sum_le_sum (fun n hn => by
        have hnp : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
        calc _ ≤ ‖f n‖^2 := pow_le_pow_left₀ (norm_nonneg _) (hnrm n) _
             _ = (n:ℝ)*(‖f n‖^2/n) := by field_simp
             _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hn).2) (by positivity))
    _ = (N:ℝ)*∑ n∈Icc 1 N,‖f n‖^2/n := (mul_sum ..).symm
    _ ≤ (l*X)*l^(2*((2*k)*(2*k)+2)) := mul_le_mul hN hE (sum_nonneg (fun n _ => by positivity)) (by positivity)
    _ = (X:ℝ)*l^(2*((2*k)*(2*k)+2)+1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by dsimp only [C]; omega)) hxr.le
  have hmean (η : ℝ) (hη : 0 ≤ η) (hηH : η ≤ (H:ℝ)/X) :
      (∫ y in Set.Icc (X:ℝ) (4*X), ‖sharpWindow (Icc 1 N) c η y‖) ≤ X*H/P^8 := by
    simpa only [P,←pow_mul] using hband H hr hHX χ hq hχ hcap j d hd i i' hne h₁ h₂ T η hη hηH hT hhi
  have hh := additive_mesh_saving hx hH hHX hP hPH (Icc 1 N) c hmass hmean t ht
  have hid (x : ℕ) : (∑ n∈(Icc 1 N).filter (fun n => n∈Ioc x (x+t x)),c n)=∑ n∈Ioc x (x+t x),c n := by
    apply sum_subset_zero_on_sdiff (fun n hn => (mem_filter.mp hn).2) _ (fun _ _ => rfl)
    intro n hn
    obtain ⟨hI,hout⟩ := mem_sdiff.mp hn
    have hn0 := (mem_Ioc.mp hI).1
    have hgt : N < n := lt_of_not_ge (fun h => hout (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h⟩,hI⟩))
    have he : f n=0 := box_above_cutoff U j.val d hgt
    simp [c,he]
  simp_rw [hid] at hh
  exact hh.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hlp _) (pow_le_pow_right₀ hl1 (by dsimp only [C]; omega : A ≤ C)))

private theorem smooth_divisor_geometric {X x H t d : ℕ} (hX : 4 ≤ X) (hx : x+1+t ≤4*X) (ht : t ≤ H)
    (hd : 0 < d) (hD : d ≤ H) (U j i b : ℕ) (hi : i < j+1) (θ : ℝ) :
    ‖∑ n∈(Ioc x (x+t)).filter (fun m => d ∣ m), (boxFactor U j i b (n/d):ℂ)*(MinorArcs.phase θ)^n‖ ≤
      8*Real.log X*MinorArcs.divisorEnvelope H θ d := by
  let N := scale b
  let g := fun (s : ℝ) (n : ℕ) => (Real.log (n:ℝ))^ShortAPSmoothedFactor.logDegree i * smoothStep (((n:ℝ)/N)/s)
  let I := (Ioc x (x+t)).filter (fun m => d ∣ m)
  let Z := MinorArcs.phase θ
  let C := MinorArcs.divisorEnvelope H θ d
  have hn : 0 < N := scale_pos _
  have hC : 0 ≤ C := MinorArcs.divisorEnvelope_nonneg ..
  have hXr : (4:ℝ) ≤ X := by exact_mod_cast hX
  have hXpos : 0 <(X:ℝ) := by linarith
  have hl1 : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hXpos).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hmax := MinorArcs.log_mono_nat ((Nat.div_le_self (x+1+(t-1)) d).trans (show x+1+(t-1) ≤4*X by omega))
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hXpos.ne'] at hmax
  have hlast : Real.log (((x+1+(t-1))/d:ℕ):ℝ) ≤2*Real.log X := by
    linarith only [hmax,Real.log_le_log (by norm_num : (0:ℝ) <4) hXr]
  have hpow : (Real.log (((x+1+(t-1))/d:ℕ):ℝ))^(ShortAPSmoothedFactor.logDegree i) ≤2*Real.log X := by
    by_cases he : i=0
    · simpa [ShortAPSmoothedFactor.logDegree,he] using hlast
    · simp only [ShortAPSmoothedFactor.logDegree,ite_eq_right he,pow_zero]; linarith
  have hG (s : ℝ) (hs : 0 < s) : ‖∑ n∈I,(g s (n/d):ℂ)*Z^n‖≤4*Real.log X*C := by
    have hmono : Monotone (g s) := by
      intro a b hab
      apply mul_le_mul (pow_le_pow_left₀ (Real.log_natCast_nonneg _) (MinorArcs.log_mono_nat hab) _)
      · apply Real.smoothTransition.monotone
        change (a:ℝ)/N/s-1 ≤ (b:ℝ)/N/s-1
        gcongr
      · exact Real.smoothTransition.nonneg _
      · exact pow_nonneg (Real.log_natCast_nonneg _) _
    have hnon (n : ℕ) : 0 ≤ g s n := mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) (Real.smoothTransition.nonneg _)
    have hh := MinorArcs.monotone_cofactor_geometric (x:=x) hd hD ht θ (g s) hmono hnon
    apply hh.trans
    have hstep : smoothStep (((((x+1+(t-1))/d:ℕ):ℝ)/N)/s) ≤1 := Real.smoothTransition.le_one _
    have hv : g s ((x+1+(t-1))/d) ≤ 2*Real.log X :=
      (mul_le_of_le_one_right (pow_nonneg (Real.log_natCast_nonneg _) _) hstep).trans hpow
    exact mul_le_mul_of_nonneg_right (by linarith only [hv]) hC
  have hex : (∑ n∈I,(boxFactor U j i b (n/d):ℂ)*Z^n) = (∑ n∈I,(g 1 (n/d):ℂ)*Z^n)-(∑ n∈I,(g 2 (n/d):ℂ)*Z^n) := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro n hnI
    obtain ⟨hnI,hdn⟩ := mem_filter.mp hnI
    have hnp : 0 < n := (Nat.zero_le x).trans_lt (mem_Ioc.mp hnI).1
    have hnd : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hnp hdn) hd
    have he := ShortAPSmoothedFactor.boxFactor_coeff (H:=U) (b:=b) hi hnd
    change (boxFactor U j i b (n/d):ℂ)=_ at he
    rw [he,←sub_mul]
    simp only [g,N,ShortAPSmoothedFactor.smoothCutoff,smoothWeight,div_one,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub,mul_sub]
  change ‖∑ n∈I,(boxFactor U j i b (n/d):ℂ)*Z^n‖≤ _
  rw [hex]
  exact (norm_sub_le ..).trans ((add_le_add (hG 1 (by norm_num)) (hG 2 (by norm_num))).trans_eq (by ring))

/-- A whole Type I convolution with a bounded, short first coefficient has the translated hyperbolic cost. -/
theorem smooth_typeI_cost {X x t H D : ℕ} (hX : 4 ≤ X) (hx : x+1+t ≤4*X) (ht : t ≤ H) (hD : D ≤ H)
    (α : ArithmeticFunction ℝ) (hs : ∀ n>D, α n=0) {T : ℝ} (hT : 0 ≤ T) (hc : ∀ n, |α n|≤ T)
    (U j i b : ℕ) (hi : i < j+1) (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q) (hcop : IsCoprime a (q:ℤ))
    (hacc : |θ-(a:ℝ)/q|≤1/(q:ℝ)^2) :
    ‖∑ n∈Ioc x (x+t), ((α*boxFactor U j i b) n:ℂ)*(MinorArcs.phase θ)^n‖ ≤
      T*(8*Real.log X)*Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337.RealTypeI.hyperbolicCost (2*(H:ℝ)) D q := by
  have hsum : (∑ d∈Ioc 0 D,MinorArcs.divisorEnvelope H θ d) ≤ Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337.RealTypeI.hyperbolicCost (2*(H:ℝ)) D q := by
    exact_mod_cast Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337.VaughanHyperbolic.sum_variable_reciprocal_Ioc_le θ a q hq hcop hacc (2*H) D
  change ‖MinorArcs.intervalSum (α*boxFactor U j i b) x t (MinorArcs.phase θ)‖ ≤ _
  rw [MinorArcs.window_convolution _ _ D _ _ _ hs]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ d∈Ioc 0 D,(T*(8*Real.log X))*MinorArcs.divisorEnvelope H θ d := by
      apply sum_le_sum
      intro d hd
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul (hc d) (smooth_divisor_geometric hX hx ht (mem_Ioc.mp hd).1 ((mem_Ioc.mp hd).2.trans hD) U j i b hi θ)
        (norm_nonneg _) hT).trans_eq (by ring)
    _ = (T*(8*Real.log X))*(∑ d∈Ioc 0 D,MinorArcs.divisorEnvelope H θ d) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (mul_nonneg hT (mul_nonneg (by norm_num) (Real.log_natCast_nonneg X)))

private theorem divisor_order_mono {s t : ℕ} (h : s ≤ t) (n : ℕ) : (ArithmeticFunction.zeta^s) n ≤ (ArithmeticFunction.zeta^t) n := by
  induction h with
  | refl => exact le_rfl
  | @step t h ih =>
    apply ih.trans
    rw [pow_succ,ArithmeticFunction.mul_zeta_apply]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact single_le_sum (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩)

private theorem log_degree_cap {X n : ℕ} (hX : 3 ≤ X) (hn : n ≤3*X) (d : ℕ) (hd : d ≤1) :
    (Real.log (n:ℝ))^d ≤ 3*Real.log X := by
  have hmax := (MinorArcs.log_mono_nat hn).trans (MinorArcs.log_three_mul hX)
  have hl1 : 1 ≤ Real.log X := (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < X by omega))).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast hX))
  have h3 : 1 ≤3*Real.log X := by linarith
  calc _ ≤ (3*Real.log X)^d := pow_le_pow_left₀ (Real.log_natCast_nonneg n) (by linarith only [hmax,hl1]) _
       _ ≤ _ := by simpa only [pow_one] using pow_le_pow_right₀ h3 hd

private theorem group_square_bound {X k d : ℕ} (hX : 3 ≤ X) (hd : d ≤3*X) (U : ℕ) {j : ℕ} (b : Choice j)
    (S : Finset (↥(blockIndices j))) (hs : S.card ≤2*k) :
    |groupFactor U b S d|^2 ≤ (((ArithmeticFunction.zeta^((2*k)*(2*k))) d:ℕ):ℝ)*(3*Real.log X)^2 := by
  let f := fun i : ↥(blockIndices j) => ShortAPSmoothedFactor.complexCoeffs (boxFactor U j i.val (b i.val i.property))
  let deg := fun i : ↥(blockIndices j) => ShortAPSmoothedFactor.logDegree i.val
  have he := congrArg (fun g : ArithmeticFunction ℂ => g d) (complex_coeff_product S (fun i => boxFactor U j i.val (b i.val i.property)))
  change (groupFactor U b S d:ℂ)=(∏ i∈S,f i) d at he
  have hcoef := ShortAPComplementSampling.convolution_product_coeff S f deg (fun i _ n hn =>
    ShortAPSmallConductorProduct.sampling_coeff U j i.val (b i.val i.property) n hn) d
  rw [←he,Complex.norm_real,Real.norm_eq_abs] at hcoef
  have hdg : (∑ i∈S,deg i) ≤1 := (sum_le_sum_of_subset (show S ⊆ (blockIndices j).attach from fun _ _ => mem_attach ..)).trans
    (ShortAPSmallConductorProduct.sampling_degree j)
  have ht : ((ArithmeticFunction.zeta^S.card) d)^2 ≤ (ArithmeticFunction.zeta^((2*k)*(2*k))) d :=
    (show ((ArithmeticFunction.zeta^S.card) d)^2 ≤ (ArithmeticFunction.zeta^(S.card*S.card)) d by simpa only [sq] using ShortAPDivisor.divisor_tuple_mul_le S.card S.card d).trans (divisor_order_mono (Nat.mul_le_mul hs hs) d)
  have hh := hcoef.trans (mul_le_mul_of_nonneg_left (log_degree_cap hX hd _ hdg) (Nat.cast_nonneg _))
  apply (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (sq_nonneg _)

private theorem group_tail_point {X k n : ℕ} (hX : 3 ≤ X) (hn : n ≤3*X) (U : ℕ) {j : ℕ} (b : Choice j)
    (S : Finset (↥(blockIndices j))) (hs : S.card ≤2*k) (i l : ℕ) {T : ℝ} (hT : 0 < T) :
    let α := groupFactor U b S
    let β := boxFactor U j i l
    |(α*β) n-(MinorArcs.clipCoefficient α T*β) n| ≤ (27*(Real.log X)^3/T)*(((ArithmeticFunction.zeta^((2*k)*(2*k)+1)) n:ℕ):ℝ) := by
  let α := groupFactor U b S
  let β := boxFactor U j i l
  let a := α-MinorArcs.clipCoefficient α T
  dsimp only
  have hid : (α*β) n-(MinorArcs.clipCoefficient α T*β) n=(a*β) n := by dsimp only [a]; rw [sub_mul]; rfl
  change |(α*β) n-(MinorArcs.clipCoefficient α T*β) n|≤ _
  rw [hid,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun d m => a d*β m)]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ d∈n.divisors,(27*(Real.log X)^3/T)*(((ArithmeticFunction.zeta^((2*k)*(2*k))) d:ℕ):ℝ) := by
      apply sum_le_sum
      intro d hd
      have hβ : |β (n/d)|≤3*Real.log X := by
        have hnd := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
        have he := ShortAPSmallConductorProduct.sampling_coeff U j i l (n/d) hnd
        rw [ShortAPSmoothedFactor.complexCoeffs_apply,Complex.norm_real,Real.norm_eq_abs] at he
        exact he.trans (log_degree_cap hX ((Nat.div_le_self ..).trans hn) _ (ShortAPSmoothedFactor.logDegree_le_one _))
      have hα : |a d| ≤ (((ArithmeticFunction.zeta^((2*k)*(2*k))) d:ℕ):ℝ)*(3*Real.log X)^2/T :=
        (MinorArcs.clip_tail α T d hT).trans (div_le_div_of_nonneg_right (group_square_bound hX ((Nat.divisor_le hd).trans hn) U b S hs) hT.le)
      rw [abs_mul]
      exact (mul_le_mul hα hβ (abs_nonneg _) (by positivity)).trans_eq (by ring)
    _ = _ := by rw [←mul_sum,pow_succ ArithmeticFunction.zeta ((2*k)*(2*k)),ArithmeticFunction.mul_zeta_apply,Nat.cast_sum]

private noncomputable def divisorTail (X k p n : ℕ) : ℝ :=
  (27*(Real.log X)^3/(Real.log X)^p)*(((ArithmeticFunction.zeta^((2*k)*(2*k)+1)) n:ℕ):ℝ)

private theorem divisorTail_nonneg (X k p n : ℕ) : 0 ≤ divisorTail X k p n := by
  have hl := Real.log_natCast_nonneg X
  unfold divisorTail; positivity

private theorem divisorTail_mass (A k : ℕ) : ∀ᶠ X : ℕ in Filter.atTop,
    (∑ n∈Ioc 0 (3*X),divisorTail X k (2*A+(2*k)*(2*k)+4) n) ≤ X/(Real.log X)^(2*A) := by
  let r := (2*k)*(2*k)
  have hlm := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlm.eventually_ge_atTop (max 2 (81*(3:ℝ)^r)),Filter.eventually_ge_atTop (3:ℕ)] with X hL hX
  let l := Real.log (X:ℝ)
  have hl := le_of_max_le_left hL
  change 2 ≤ l at hl
  have hlp : 0 < l := by linarith
  have hmax : 81*(3:ℝ)^r ≤ l := le_of_max_le_right hL
  have hs := Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337.DivisorSquareMean.sum_zeta_pow_le_harmonic r (3*X)
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] at hs
  have hh : (harmonic (3*X):ℝ) ≤3*l := (harmonic_le_one_add_log _).trans (by linarith only [MinorArcs.log_three_mul hX,hl])
  have hhn := Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg (3*X)
  simp only [divisorTail,←mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hhn hh r) (by positivity)))
    (by positivity : 0 ≤27*l^3/l^(2*A+r+4)))
  calc _ = ((X:ℝ)/l^(2*A))*(81*(3:ℝ)^r/l) := by rw [pow_add l (2*A+r) 4,pow_add l (2*A) r,mul_pow]; field_simp [hlp.ne']; ring
       _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hlp).mpr hmax)

/-- Every box with one smooth factor and short complementary support has arbitrary minor-arc savings. -/
theorem single_long_boxes (A k : ℕ) : ∃ B : ℕ, ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ,
    (X:ℝ)^(1/3:ℝ) ≤ H → H ≤ X → ∃ E : Finset ℕ, (E.card:ℝ) ≤ X/(Real.log X)^A ∧ ∀ x∈Ico X (2*X), x∉E →
    ∀ t ≤ H, ∀ z : ℂ, ‖z‖=1 → ¬MinorArcs.nearRational X H B (B+1) z → ∀ U : ℕ, ∀ j : Fin k, ∀ b : Choice j.val,
    ∀ i : ↥(blockIndices j.val), i.val < j.val+1 →
    (∀ n : ℕ, groupFactor U b ((blockIndices j.val).attach.erase i) n≠0 → (n:ℝ) ≤(X:ℝ)^(1/40:ℝ)) →
    ‖∑ n∈Ioc x (x+t), (boxProduct U j.val b n:ℂ)*z^n‖≤ H/(Real.log X)^A := by
  let K := A+1
  let p := 2*K+(2*k)*(2*k)+4
  let B := p+K+3
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  refine ⟨B,?_⟩
  filter_upwards [divisorTail_mass K k,MinorArcs.reduced_approximant B,
    hn.eventually (ThinBoundary.eventual_log_power B (1/6) 1 (by norm_num)),
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 576,Filter.eventually_ge_atTop (4:ℕ)] with X hmass hrat hscale hlog hX
  intro H hlo hHX
  let l := Real.log (X:ℝ)
  let D := ⌊(X:ℝ)^(1/40:ℝ)⌋₊
  have hx1 : 1 ≤(X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hxp : 0 <(X:ℝ) := by linarith
  change 576 ≤ l at hlog
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hHp : 0 < H := by exact_mod_cast (Real.rpow_pos_of_pos hxp (1/3:ℝ)).trans_le hlo
  have hD : (D:ℝ) ≤(H:ℝ)/l^B := by
    apply (le_div_iff₀ (pow_pos hlp _)).mpr
    have hd := (Nat.floor_le (Real.rpow_nonneg hxp.le (1/40:ℝ))).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/40:ℝ) ≤1/6))
    have hL : l^B ≤(X:ℝ)^(1/6:ℝ) := by simpa only [one_mul] using hscale
    calc _ ≤ (X:ℝ)^(1/6:ℝ)*(X:ℝ)^(1/6:ℝ) := mul_le_mul hd hL (pow_nonneg hlp.le _) (by positivity)
         _ = (X:ℝ)^(1/3:ℝ) := by rw [←Real.rpow_add hxp]; norm_num
         _ ≤ _ := hlo
  have hDH : D ≤ H := by exact_mod_cast hD.trans (div_le_self (Nat.cast_nonneg H) (one_le_pow₀ hl1))
  obtain ⟨E,hE,hstart⟩ := RationalArcs.start_budget_of_mass (divisorTail X k p) (divisorTail_nonneg X k p)
    (by omega : 2 ≤ X) hHp hHX hmass
  refine ⟨E,hE.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg X) (pow_pos hlp _) (pow_le_pow_right₀ hl1 (Nat.le_succ A))),?_⟩
  intro x hx hnot t ht z hz hoff U j b i hi hsupport
  let S := (blockIndices j.val).attach.erase i
  let α := groupFactor U b S
  let β := boxFactor U j.val i.val (b i.val i.property)
  let c := MinorArcs.clipCoefficient α (l^p)
  let I := Ioc x (x+t)
  have hcard : S.card ≤2*k := calc
    _ ≤ (blockIndices j.val).attach.card := card_le_card (erase_subset ..)
    _ = 2*(j.val+1) := by simp [blockIndices]
    _ ≤ _ := Nat.mul_le_mul_left 2 j.isLt
  have hbox : boxProduct U j.val b=α*β := by
    unfold boxProduct
    exact (prod_erase_mul _ (fun i : ↥(blockIndices j.val) => boxFactor U j.val i.val (b i.val i.property)) (mem_attach _ i)).symm
  have hs (n : ℕ) (hd : D < n) : c n=0 := by
    have hα : α n=0 := by by_contra h; exact (not_le_of_gt hd) (Nat.le_floor (hsupport n h))
    change (if |α n|≤ l^p then α n else 0)=0
    rw [hα]; split <;> rfl
  have hc (n : ℕ) : |c n| ≤ l^p := by
    change |if |α n|≤ l^p then α n else 0|≤ _
    split
    · rename_i h; exact h
    · simpa only [abs_zero] using pow_nonneg hlp.le p
  have h3 := (mem_Ico.mp hx).2
  let θ := z.arg/(2*Real.pi)
  have heθ : MinorArcs.phase θ=z := MinorArcs.phase_from_arg z hz
  obtain ⟨a,q,hq,hcop,hacc,hden,hup⟩ := hrat H hlo θ (by rw [heθ]; exact hoff)
  have hgeo := smooth_typeI_cost hX (by omega : x+1+t ≤4*X) ht hDH c hs (pow_nonneg hlp.le p) hc U j.val i.val
    (b i.val i.property) hi θ a q hq hcop hacc
  rw [heθ] at hgeo
  have hcost := MinorArcs.hyperbolic_short_bound (X:=X) (by change 2 ≤ l; linarith) hHX hq hD hden.le hup
  have hmain : ‖∑ n∈I,((c*β) n:ℂ)*z^n‖≤(H:ℝ)/l^K := by
    apply hgeo.trans
    calc _ ≤ l^p*(8*l)*(72*((H:ℝ)/l^B)*l) := mul_le_mul_of_nonneg_left hcost (by positivity)
         _ = ((H:ℝ)/l^K)*(576/l) := by dsimp only [B]; simp only [pow_add]; field_simp [hlp.ne']; ring
         _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hlp).mpr hlog)
  have htail : ‖(∑ n∈I,((α*β) n:ℂ)*z^n)-(∑ n∈I,((c*β) n:ℂ)*z^n)‖≤(H:ℝ)/l^K := by
    rw [←sum_sub_distrib]
    apply (norm_sum_le ..).trans
    calc _ ≤ ∑ n∈I,divisorTail X k p n := by
            apply sum_le_sum
            intro n hn
            rw [←sub_mul,←Complex.ofReal_sub,norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
            have hn3 : n ≤3*X := by have := (mem_Ioc.mp hn).2; omega
            exact group_tail_point (by omega : 3 ≤ X) hn3 U b S hcard i.val (b i.val i.property) (pow_pos hlp p)
         _ ≤ ∑ n∈Ioc x (x+H),divisorTail X k p n := sum_le_sum_of_subset_of_nonneg
           (Ioc_subset_Ioc le_rfl (by omega)) (fun _ _ _ => divisorTail_nonneg ..)
         _ ≤ _ := hstart x hx hnot
  simp_rw [hbox]
  let u := ∑ n∈I,((α*β) n:ℂ)*z^n
  let v := ∑ n∈I,((c*β) n:ℂ)*z^n
  calc ‖u‖ = ‖(u-v)+v‖ := by rw [sub_add_cancel]
       _ ≤ _ := norm_add_le ..
       _ ≤ (H:ℝ)/l^K+H/l^K := add_le_add htail hmain
       _ = ((H:ℝ)/l^A)*(2/l) := by dsimp only [K]; rw [pow_succ]; ring
       _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hlp).mpr (by linarith))

private theorem curvature_budget {X H x : ℕ} (hH : 0 < H) (hX : 0 < X) (hx : X≤ x) {T : ℝ} (c : ℕ)
    (hl : 3≤ Real.log X) (ht : |T|≤((X:ℝ)/H)^2*(Real.log X)^c) :
    1+(H:ℝ)*(|T| * (((H:ℝ)+1)/(x:ℝ)^2))≤(Real.log X)^(c+2) := by
  let l := Real.log (X:ℝ)
  have hlp : 0< l := by change 3≤ l at hl; linarith
  have h1 : 1≤(H:ℝ) := by exact_mod_cast hH
  have hHp : 0<(H:ℝ) := by exact_mod_cast hH
  have hxp : 0<(X:ℝ) := by exact_mod_cast hX
  have hx' : 0<(x:ℝ) := by exact_mod_cast hX.trans_le hx
  have hbound : (H:ℝ)*(|T| * (((H:ℝ)+1)/(x:ℝ)^2)) ≤ 2*l^c := calc
    _ ≤ (H:ℝ)*((((X:ℝ)/H)^2*l^c)*(2*H/(X:ℝ)^2)) := by
      apply mul_le_mul_of_nonneg_left _ hHp.le
      exact mul_le_mul ht (div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hxp)
        (pow_le_pow_left₀ hxp.le (Nat.cast_le.mpr hx) 2)) (by positivity) (by positivity)
    _ = _ := by field_simp
  have hpow : 1≤ l^c := one_le_pow₀ (by change 3≤ l at hl; linarith)
  change _≤ l^(c+2)
  rw [pow_add]
  have hthree : 3≤ l^2 := by change 3≤ l at hl; nlinarith [sq_nonneg (l-1)]
  linarith only [hbound,hpow,mul_le_mul_of_nonneg_left hthree (pow_nonneg hlp.le c)]

/-- All rational phases and all single-long boxes share the exceptional origins for a fixed high logarithmic twist. -/
theorem single_long_log_twist (A k b c : ℕ) : ∃ K : ℕ, ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ,
    (X:ℝ)^(1/3:ℝ)≤ H → H≤ X → ∀ T : ℝ, (X:ℝ)/H*(Real.log X)^K≤|T| → |T|≤(X:ℝ)*Real.sqrt X →
    |T|≤((X:ℝ)/H)^2*(Real.log X)^c → ∃ E : Finset ℕ, (E.card:ℝ)≤2*X/(Real.log X)^A ∧
      ∀ x∈Ico X (2*X), x∉E → ∀ t≤ H, ∀ w : ℂ, ‖w‖=1 → RationalArcs.smallOrder X w b → ∀ U : ℕ,
      ∀ j : Fin k, ∀ d : Choice j.val, ∀ i : ↥(blockIndices j.val), i.val< j.val+1 →
      (∀ n : ℕ, groupFactor U d ((blockIndices j.val).attach.erase i) n≠0 → (n:ℝ)≤(X:ℝ)^(1/40:ℝ)) →
      ‖∑ n∈Ioc x (x+t), (boxProduct U j.val d n:ℂ)*w^n*LogTwist.weight T n‖≤ H/(Real.log X)^A := by
  let P := A+(c+2)
  obtain ⟨B,hsingle⟩ := single_long_boxes P k
  obtain ⟨K,hbad⟩ := MovingArcs.high_phase_exceptions P (B+b) (B+1)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨K+1,?_⟩
  filter_upwards [hsingle,hbad,hlog.eventually_ge_atTop 8,Filter.eventually_ge_atTop (2:ℕ)] with X hsingle hbad hl hX
  intro H hlo hHX T hTlo hThi hTmax
  let l := Real.log (X:ℝ)
  change 8≤ l at hl
  have hlp : 0< l := by linarith
  have hx : 0< X := by omega
  have hxr : 0<(X:ℝ) := by exact_mod_cast hx
  have hH : 0< H := by exact_mod_cast (Real.rpow_pos_of_pos hxr (1/3:ℝ)).trans_le hlo
  let R := T/(2*Real.pi)
  have hR : |R|=|T|/(2*Real.pi) := abs_div T _ |>.trans (by rw [abs_of_pos (by positivity : 0<2*Real.pi)])
  have hRL : (X:ℝ)/H*l^K ≤ |R| := by
    rw [hR]; apply (le_div_iff₀ (by positivity)).mpr
    have hh : 2*Real.pi≤ l := by linarith [Real.pi_le_four]
    change (X:ℝ)/H*l^(K+1)≤|T| at hTlo
    rw [pow_succ] at hTlo
    linarith only [hTlo,mul_le_mul_of_nonneg_left hh (by positivity : 0≤(X:ℝ)/H*l^K)]
  have hRU : |R|≤(X:ℝ)*Real.sqrt X := by
    rw [hR]; exact (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans hThi
  obtain ⟨E,hE,hgood⟩ := hsingle H hlo hHX
  let F := (Ico X (2*X)).filter (fun x : ℕ => MinorArcs.nearRational X H (B+b) (B+1) (MinorArcs.phase (R/(x:ℝ))))
  have hF : (F.card:ℝ)≤ X/l^P := hbad H hlo hHX R hRL hRU
  have hden : l^A≤ l^P := pow_le_pow_right₀ (by linarith) (by dsimp only [P]; omega)
  refine ⟨E∪F,?_,?_⟩
  · have hstep : ((E∪F).card:ℝ)≤ E.card+F.card := by exact_mod_cast card_union_le E F
    have h := div_le_div_of_nonneg_left (Nat.cast_nonneg X) (pow_pos hlp _) hden
    exact hstep.trans ((add_le_add (hE.trans h) (hF.trans h)).trans_eq (by change (X:ℝ)/l^A+X/l^A=2*X/l^A; ring))
  · intro x hxi hnot t ht w hw horder U j d i hi hsupport
    have he : LogTwist.e (T/x)=MinorArcs.phase (R/(x:ℝ)) := (LogTwist.e_turns _).trans (by dsimp only [R]; congr 1; ring)
    have hfar : ¬MinorArcs.nearRational X H B (B+1) (w*LogTwist.e (T/x)) := by
      intro h
      have hn := LogTwist.rational_translate hw horder h
      rw [he] at hn
      exact hnot (mem_union_right _ (mem_filter.mpr ⟨hxi,hn⟩))
    let f := fun n => (boxProduct U j.val d n:ℂ)
    have hf (s : ℕ) (hs : s≤ t) : ‖∑ n∈Ioc x (x+s), f n*(w*LogTwist.e (T/x))^n‖≤ H/l^P :=
      hgood x hxi (fun he => hnot (mem_union_left _ he)) s (hs.trans ht) (w*LogTwist.e (T/x))
        (by rw [norm_mul,hw,LogTwist.unit,one_mul]) hfar U j d i hi hsupport
    have hh := LogTwist.transfer_from_linear (hx:=hx.trans_le (mem_Ico.mp hxi).1) ht f T (by positivity) hf
    have hcurv := curvature_budget hH hx (mem_Ico.mp hxi).1 c (by change 3≤ l; linarith) hTmax
    exact hh.trans ((mul_le_mul_of_nonneg_left hcurv (by positivity : 0≤(H:ℝ)/l^P)).trans_eq (by
      change (H:ℝ)/l^(A+(c+2))*l^(c+2)=H/l^A
      rw [pow_add l A (c+2)]; field_simp))

/-- A bounded periodic coefficient is a sum of additive characters with total coefficient norm at most its period. -/
theorem periodic_weight_bound {q : ℕ} [NeZero q] (f : ZMod q→ℂ) (hf : ∀ u, ‖f u‖ ≤ 1)
    (I : Finset ℕ) (g : ℕ→ℂ) {B : ℝ}
    (hs : ∀ u : ℂ, ‖u‖=1 → u^q=1 → ‖∑ n∈I,g n*u^n‖ ≤ B) : ‖∑ n∈I,g n*f (n:ZMod q)‖ ≤ q*B := by
  let d := fun j : ZMod q => (q:ℂ)⁻¹*(ZMod.dft f j)
  let ω := fun j : ZMod q => ZMod.stdAddChar j
  have hqp : 0 < (q:ℝ) := by exact_mod_cast (NeZero.pos q)
  have hunit (j : ZMod q) : ‖ω j‖=1 := by simp [ω,ZMod.stdAddChar_apply]
  have hpow (j : ZMod q) (n : ℕ) : ZMod.stdAddChar (j*(n:ZMod q))=(ω j)^n := by
    rw [mul_comm,←nsmul_eq_mul,AddChar.map_nsmul_eq_pow]
  have horder (j : ZMod q) : (ω j)^q=1 := by rw [←hpow]; simp
  have hd (j : ZMod q) : ‖d j‖ ≤ 1 := by
    have hF : ‖ZMod.dft f j‖ ≤ (q:ℝ) := calc
      _ ≤ ∑ p : ZMod q, ‖ZMod.stdAddChar (-(p*j))*f p‖ := norm_sum_le ..
      _ ≤ ∑ _p : ZMod q,(1:ℝ) := sum_le_sum (fun p _ => by rw [norm_mul,show ‖ZMod.stdAddChar (-(p*j))‖=1 from hunit _,one_mul]; exact hf p)
      _ = _ := by simp
    simpa only [d,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_cancel₀ hqp.ne'] using
      (mul_le_mul_of_nonneg_left hF (inv_nonneg.mpr hqp.le))
  have hex (n : ℕ) : f (n:ZMod q)=∑ j : ZMod q,d j*(ω j)^n := by
    have h := congrFun ((ZMod.dft (N:=q) (E:=ℂ)).symm_apply_apply f) (n:ZMod q)
    rw [ZMod.invDFT_apply] at h
    simp only [smul_eq_mul,hpow,mul_sum] at h
    rw [←h]
    apply sum_congr rfl
    intro j _; dsimp only [d]; ring
  have eq : (∑ n∈I,g n*f (n:ZMod q))=∑ j : ZMod q,d j*(∑ n∈I,g n*(ω j)^n) := by
    calc _ = ∑ n∈I,∑ j : ZMod q,g n*(d j*(ω j)^n) := by simp_rw [hex,mul_sum]
         _ = ∑ j : ZMod q,∑ n∈I,g n*(d j*(ω j)^n) := sum_comm
         _ = _ := by apply sum_congr rfl; intro j _; rw [mul_sum]; apply sum_congr rfl; intro n _; ring
  rw [eq]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _j : ZMod q,B := by
          apply sum_le_sum
          intro j _
          rw [norm_mul]
          exact (mul_le_mul (hd j) (hs (ω j) (hunit j) (horder j)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
       _ = _ := by simp

/-- With four terms in the identity, every box either has two polynomial-sized slots or one smooth slot with very short complement. -/
private theorem four_factor_cases :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ j : Fin 4,
    ∀ d∈activeChoices (3*X) (rangeCutoff ((3*X:ℕ):ℝ) 4) j.val X (3*X:ℕ),
    (∃ i i' : ↥(blockIndices j.val), i≠i' ∧ (X:ℝ)^(1/1000:ℝ) ≤ scale (d i.val i.property) ∧
      (X:ℝ)^(1/1000:ℝ) ≤ scale (d i'.val i'.property)) ∨
    (∃ i : ↥(blockIndices j.val), i.val < j.val+1 ∧ ∀ n : ℕ,
      groupFactor (rangeCutoff ((3*X:ℕ):ℝ) 4) d ((blockIndices j.val).attach.erase i) n≠0 → (n:ℝ) ≤ (X:ℝ)^(1/40:ℝ)) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp hn).eventually_ge_atTop ((4:ℝ)^8),
    Filter.eventually_ge_atTop (3:ℕ)] with X hconst hX
  intro j d hd
  let U := rangeCutoff ((3*X:ℕ):ℝ) 4
  let I := (blockIndices j.val).attach
  let r := (X:ℝ)^(1/1000:ℝ)
  let s := fun i : ↥(blockIndices j.val) => scale (d i.val i.property)
  have hx1 : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hxp : 0 < (X:ℝ) := by linarith
  have hr : 1 ≤ r := Real.one_le_rpow hx1.le (by norm_num)
  have hI : I.card ≤ 8 := by simpa only [I,card_attach,blockIndices,card_range] using Nat.mul_le_mul_left 2 j.isLt
  have hne : I.Nonempty := by
    let i : ↥(blockIndices j.val) := ⟨0,by simp [blockIndices]⟩
    exact ⟨i,mem_attach ..⟩
  obtain ⟨i,hi,hmax⟩ := I.exists_max_image s hne
  by_cases ho : ∃ u∈I.erase i, r ≤ s u
  · obtain ⟨u,hu,hur⟩ := ho
    exact Or.inl ⟨u,i,(mem_erase.mp hu).1,hur,hur.trans (hmax u (mem_erase.mp hu).2)⟩
  push Not at ho
  let F := I.erase i
  have hFc : F.card ≤ 8 := (card_le_card (erase_subset ..)).trans hI
  have hshort : (∏ u∈F,s u) ≤ r^8 := calc
    _ ≤ ∏ _u∈F,r := prod_le_prod₀ (fun u _ => (scale_pos _).le) (fun u hu => (ho u hu).le)
    _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ hr hFc
  have hfour : (4:ℝ)^I.card ≤ (X:ℝ)^(1/100:ℝ) := (pow_le_pow_right₀ (by norm_num) hI).trans hconst
  have htail : (4:ℝ)^I.card*(∏ u∈F,s u) ≤ (X:ℝ)^(1/40:ℝ) := calc
    _ ≤ (X:ℝ)^(1/100:ℝ)*r^8 := mul_le_mul hfour hshort (prod_nonneg (fun _ _ => (scale_pos _).le)) (by positivity)
    _ = (X:ℝ)^((1/100:ℝ)+(1/1000:ℝ)*8) := by dsimp only [r]; rw [Real.rpow_add hxp,Real.rpow_mul hxp.le]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  have hbig : (X:ℝ) ≤ (4:ℝ)^I.card*scales j.val d := by
    have h := (active_box_scales hd).1
    have hIcard : I.card=2*(j.val+1) := by simp [I,blockIndices]
    rw [hIcard]
    exact ((div_le_iff₀ (by positivity)).mp h).trans_eq (mul_comm ..)
  have hprod : scales j.val d=(∏ u∈F,s u)*s i := (prod_erase_mul _ _ hi).symm
  have hgiant : (X:ℝ) ≤ (X:ℝ)^(1/40:ℝ)*s i := by
    rw [hprod,←mul_assoc] at hbig
    exact hbig.trans (mul_le_mul_of_nonneg_right htail (scale_pos _).le)
  have h3 : 1 ≤ ((3*X:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 3*X by omega)
  obtain ⟨hUp,hUcap⟩ := rangeCutoff_bounds h3 (by decide : 0 < 4)
  rw [Nat.floor_natCast] at hUcap
  have hscale := choice_scale_bounds (Nat.ne_of_gt hUp) hUcap (mem_filter.mp hd).1 i.property
  have hU : (U:ℝ) ≤ (X:ℝ)^(1/2:ℝ) := calc
    _ ≤ ((3*X:ℕ):ℝ)^(1/(4:ℕ):ℝ) := Nat.floor_le (by positivity)
    _ ≤ ((X:ℝ)^2)^(1/4:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) (by
        push_cast; nlinarith only [mul_nonneg hxp.le (show 0 ≤ (X:ℝ)-3 by exact sub_nonneg.mpr (Nat.cast_le.mpr hX))]) (by norm_num)
    _ = _ := by rw [←Real.rpow_two,←Real.rpow_mul hxp.le]; norm_num
  have his : i.val < j.val+1 := by
    by_contra! hn
    have hb := (hscale.2.2 (by simp [isSharp,hn])).trans hU
    have he := hgiant.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [←Real.rpow_add hxp] at he
    exact (not_le_of_gt (by simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hx1 (by norm_num : (1/40:ℝ)+1/2 < 1))) he
  refine Or.inr ⟨i,his,?_⟩
  intro n hn
  apply (group_support U d F hn).2.trans
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (card_le_card (erase_subset ..)))
    (prod_nonneg (fun u _ => (scale_pos _).le))).trans htail

private theorem exceptions_for_prefixes {ι : Type*} [DecidableEq ι] (S : Finset ι) (I : Finset ℕ) (H : ℕ)
    (g : ι→ℕ→ℕ→ℂ) {V τ : ℝ} (hτ : 0 < τ)
    (hmean : ∀ i∈S, ∀ t : ℕ→ℕ, (∀ x∈I, t x ≤ H) → (∑ x∈I,‖g i x (t x)‖) ≤ V) :
    ∃ E ⊆ I, (E.card:ℝ) ≤ (S.card:ℝ)*V/τ ∧ ∀ x∈I, x∉E → ∀ i∈S, ∀ t ≤ H, ‖g i x t‖ ≤ τ := by
  let J := range (H+1)
  have hj : J.Nonempty := ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  have choose_t (i : ι) (x : ℕ) := J.exists_max_image (fun t => ‖g i x t‖) hj
  choose t ht hmax using choose_t
  let E := I.filter (fun x => τ < ∑ i∈S,‖g i x (t i x)‖)
  have hs : (∑ x∈I,∑ i∈S,‖g i x (t i x)‖) ≤ (S.card:ℝ)*V := calc
    _ = ∑ i∈S,∑ x∈I,‖g i x (t i x)‖ := sum_comm
    _ ≤ ∑ _i∈S,V := sum_le_sum (fun i hi => hmean i hi (t i) (fun x _ => Nat.le_of_lt_succ (mem_range.mp (ht i x))))
    _ = _ := by simp
  refine ⟨E,filter_subset ..,(le_div_iff₀ hτ).mpr ?_,?_⟩
  · calc _ = ∑ _x∈E,τ := by simp
         _ ≤ ∑ x∈E,∑ i∈S,‖g i x (t i x)‖ := sum_le_sum (fun x hx => (mem_filter.mp hx).2.le)
         _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun x _ _ => sum_nonneg (fun i _ => norm_nonneg _))).trans hs
  · intro x hx he i hi v hv
    have hrow : (∑ j∈S,‖g j x (t j x)‖) ≤ τ := le_of_not_gt (fun h => he (mem_filter.mpr ⟨hx,h⟩))
    exact (hmax i x v (mem_range.mpr (Nat.lt_succ_of_le hv))).trans ((single_le_sum (fun j _ => norm_nonneg (g j x (t j x))) hi).trans hrow)

private theorem family_log_count (k : ℕ) (hk : 0 < k) : ∀ᶠ X : ℕ in Filter.atTop,
    ((family X k).card:ℝ)*(2:ℝ)^k ≤ (Real.log X)^(2*k+2) := by
  let C := (k:ℝ)*8^(2*k)*2^k
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 8 C),
    Filter.eventually_ge_atTop (3:ℕ)] with X hl hX
  let l := Real.log (X:ℝ)
  have hl8 : 8 ≤ l := le_of_max_le_left hl
  have hlC : C ≤ l := le_of_max_le_right hl
  have hl1 : 1 ≤ l := by linarith
  have hlp : 0 < l := by linarith
  have hlog := MinorArcs.log_three_mul hX
  change Real.log ((3*X:ℕ):ℝ) ≤ 2*l at hlog
  have hn : (Nat.log 2 (3*X):ℝ) ≤ 6*l := by
    rw [←Real.natFloor_logb_natCast]
    have h2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    apply (Nat.floor_le (div_nonneg (Real.log_natCast_nonneg _) (by linarith : 0 ≤ Real.log 2))).trans
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    linarith only [hlog,hlp,mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 6*l)]
  have hK : ((family X k).card:ℝ) ≤ (k:ℝ)*(8*l)^(2*k) := calc
    _ ≤ ((k*(Nat.log 2 (3*X)+2)^(2*k):ℕ):ℝ) := Nat.cast_le.mpr (family_count (by omega) hk)
    _ ≤ _ := by
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hn,hl1]) _) (Nat.cast_nonneg k)
  calc _ ≤ ((k:ℝ)*(8*l)^(2*k))*(2:ℝ)^k := mul_le_mul_of_nonneg_right hK (by positivity)
       _ = C*l^(2*k) := by dsimp only [C]; rw [mul_pow]; ring
       _ ≤ l*l^(2*k) := mul_le_mul_of_nonneg_right hlC (pow_nonneg hlp.le _)
       _ = l^(2*k+1) := by rw [pow_succ,mul_comm]
       _ ≤ _ := pow_le_pow_right₀ hl1 (by omega)

/-- At a fixed high logarithmic frequency the full Mangoldt sums are small for every primitive character and every interval length outside one set. -/
theorem high_primitive_mangoldt (A b v c : ℕ) : ∃ K : ℕ, ∀ᶠ X : ℕ in Filter.atTop,
    ∀ H : ℕ, (X:ℝ)^(1/3:ℝ) ≤ H → H ≤ X → RootScale b X H → ∀ T : ℝ,
    (X:ℝ)/H*(Real.log X)^K ≤ |T| → |T| ≤ (X:ℝ)*Real.sqrt X → |T| ≤ ((X:ℝ)/H)^2*(Real.log X)^c →
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ 3*X/(Real.log X)^A ∧ ∀ x∈Ico X (2*X), x∉E → ∀ t ≤ H,
      ∀ {q : ℕ} (χ : DirichletCharacter ℂ q), 0 < q → χ∈ShortAP.primitiveChars q → (q:ℝ) ≤ (Real.log X)^v →
      ‖∑ n∈Ioc x (x+t), (ArithmeticFunction.vonMangoldt n:ℂ)*(χ (n:ZMod q)*LogTwist.weight T n)‖ ≤ H/(Real.log X)^A := by
  let L := A+10
  let M := (10+2*v)+L+A
  obtain ⟨J,hJ⟩ := two_slot_prefix M v b 4 (by decide) (by norm_num : (0:ℝ) < 1/1000)
  obtain ⟨J',hJ'⟩ := single_long_log_twist (L+v) 4 v c
  let K := max (J+1) J'
  refine ⟨K,?_⟩
  filter_upwards [hJ,hJ',four_factor_cases,family_log_count 4 (by decide),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 4,
    Filter.eventually_ge_atTop (4:ℕ)] with X htwo hone hreg hfamily hlog hX
  intro H hlo hHX hr T hT hThi hTcap
  let l := Real.log (X:ℝ)
  let U := rangeCutoff ((3*X:ℕ):ℝ) 4
  let Q := ⌊l^v⌋₊
  let I := Ico X (2*X)
  let P := family X 4
  let C := ShortAP.primitiveFamily Q
  let long := fun (p : BoxSlot 4) => ∃ i i' : ↥(blockIndices p.1.val), i≠i' ∧
    (X:ℝ)^(1/1000:ℝ) ≤ scale (p.2 i.val i.property) ∧ (X:ℝ)^(1/1000:ℝ) ≤ scale (p.2 i'.val i'.property)
  let S := (P ×ˢ C).filter (fun p => long p.1)
  let g := fun (p : BoxSlot 4 × ShortAP.CharIndex) (x t : ℕ) => boxSum X x t p.1 (fun n => p.2.2 (n:ZMod p.2.1)*LogTwist.weight T n)
  change 4 ≤ l at hlog
  have hl1 : 1 ≤ l := by linarith
  have hlp : 0 < l := by linarith
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hh : 0 < (H:ℝ) := (Real.rpow_pos_of_pos hx _).trans_le hlo
  have hW : 2*((X:ℝ)/H*l^J) ≤ |T| := by
    apply le_trans _ hT
    have hpow : 2*l^J ≤ l^K := calc
      _ ≤ l*l^J := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlp.le J)
      _ = l^(J+1) := by rw [pow_succ,mul_comm]
      _ ≤ _ := pow_le_pow_right₀ hl1 (le_max_left ..)
    linarith only [mul_le_mul_of_nonneg_left hpow (div_nonneg hx.le hh.le)]
  have hWpos : 0 ≤ (X:ℝ)/H*l^J := by positivity
  have hsup : |T|+(X:ℝ)/H*l^J ≤ (X:ℝ)^2 := by
    have hs : 2 ≤ Real.sqrt (X:ℝ) := (Real.le_sqrt (by norm_num) hx.le).mpr (calc (2:ℝ)^2=4 := by norm_num
                                                                                 _ ≤ (X:ℝ) := by exact_mod_cast hX)
    have hsq := Real.sq_sqrt hx.le
    have hroot : 2*Real.sqrt (X:ℝ) ≤ X := by nlinarith only [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (X:ℝ)),hsq]
    linarith only [hThi,hW,hWpos,mul_le_mul_of_nonneg_left hroot hx.le]
  obtain ⟨E₁,hE₁,hgood₁⟩ := hone H hlo hHX T ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (le_max_right (J+1) J')) (div_nonneg hx.le hh.le)).trans hT)
    hThi hTcap
  have hmean (p : BoxSlot 4 × ShortAP.CharIndex) (hp : p∈S) (t : ℕ→ℕ) (ht : ∀ x∈I,t x ≤ H) :
      (∑ x∈I,‖g p x (t x)‖) ≤ X*H/l^M := by
    obtain ⟨hp',i,i',hne,h₁,h₂⟩ := mem_filter.mp hp
    obtain ⟨hslot,hchar⟩ := mem_product.mp hp'
    obtain ⟨hlevel,hprimitive⟩ := mem_sigma.mp hchar
    have hq := mem_Icc.mp hlevel
    have hcap : (p.2.1:ℝ) ≤ 2*l^v := (Nat.cast_le.mpr hq.2).trans ((Nat.floor_le (pow_nonneg hlp.le v)).trans (by linarith [pow_nonneg hlp.le v]))
    simpa only [g,boxSum,mul_assoc] using htwo H hr hHX p.2.2 hq.1 hprimitive hcap p.1.1 p.1.2 (mem_sigma.mp hslot).2
      i i' hne h₁ h₂ T hW hsup t ht
  obtain ⟨E₂,_,hE₂,hgood₂⟩ := exceptions_for_prefixes S I H g (τ:=(H:ℝ)/l^L) (div_pos hh (pow_pos hlp _)) hmean
  have hP : (P.card:ℝ) ≤ l^10 := (le_mul_of_one_le_right (Nat.cast_nonneg P.card) (by norm_num : 1 ≤ (2:ℝ)^4)).trans hfamily
  have hC : (C.card:ℝ) ≤ l^(2*v) := calc
    _ ≤ ((Q^2:ℕ):ℝ) := Nat.cast_le.mpr (ShortAPRegularWindow.primitiveFamily_card_le Q)
    _ ≤ (l^v)^2 := by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (pow_nonneg hlp.le v)) _
    _ = _ := by rw [←pow_mul,Nat.mul_comm v 2]
  have hS : (S.card:ℝ) ≤ l^(10+2*v) := calc
    _ ≤ (((P ×ˢ C).card:ℕ):ℝ) := Nat.cast_le.mpr (card_le_card (filter_subset ..))
    _ ≤ l^10*l^(2*v) := by rw [card_product,Nat.cast_mul]; exact mul_le_mul hP hC (Nat.cast_nonneg _) (pow_nonneg hlp.le _)
    _ = _ := (pow_add ..).symm
  have hbad₂ : (E₂.card:ℝ) ≤ (X:ℝ)/l^A := hE₂.trans (calc
    _ ≤ l^(10+2*v)*((X:ℝ)*H/l^M)/(H/l^L) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hS (by positivity)) (by positivity)
    _ = _ := by dsimp only [M]; rw [pow_add l (10+2*v+L) A,pow_add l (10+2*v) L]; field_simp)
  have hbad₁ : (E₁.card:ℝ) ≤ 2*X/l^A := hE₁.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hlp _) (pow_le_pow_right₀ hl1 (by dsimp only [L]; omega)))
  refine ⟨E₁ ∪ E₂,?_,?_⟩
  · have h : ((E₁ ∪ E₂).card:ℝ) ≤ (E₁.card:ℝ)+E₂.card := by exact_mod_cast card_union_le E₁ E₂
    linarith only [h,hbad₁,hbad₂,show 3*(X:ℝ)/l^A=2*X/l^A+X/l^A by ring]
  · intro x hxi hxout t ht q χ hq hχ hqlog
    let : NeZero q := ⟨hq.ne'⟩
    have hchar : (⟨q,χ⟩:ShortAP.CharIndex)∈C := mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq,Nat.le_floor hqlog⟩,hχ⟩
    let w := fun n : ℕ => χ (n:ZMod q)*LogTwist.weight T n
    have hbox (p : BoxSlot 4) (hp : p∈P) : ‖boxSum X x t p w‖ ≤ H/l^L := by
      by_cases h : long p
      · exact hgood₂ x hxi (fun hbad => hxout (mem_union_right _ hbad)) (p,⟨q,χ⟩) (mem_filter.mpr ⟨mem_product.mpr ⟨hp,hchar⟩,h⟩) t ht
      · obtain ⟨i,hi,hshort⟩ := (hreg p.1 p.2 (mem_sigma.mp hp).2).resolve_left h
        let f := fun n : ℕ => (boxProduct U p.1.val p.2 n:ℂ)*LogTwist.weight T n
        have hperiod := periodic_weight_bound (q:=q) (fun u => χ u) (fun u => χ.norm_le_one _) (Ioc x (x+t)) f
          (B:=(H:ℝ)/l^(L+v)) (fun u hu horder => by
            have hh := hgood₁ x hxi (fun hbad => hxout (mem_union_left _ hbad)) t ht u hu ⟨q,hq,hqlog,horder⟩ U p.1 p.2 i hi hshort
            convert hh using 2
            apply sum_congr rfl
            intro n _
            dsimp only [f]; ring)
        have he : boxSum X x t p w=∑ n∈Ioc x (x+t),f n*χ (n:ZMod q) := by
          apply sum_congr rfl; intro n _; dsimp only [w,f]; ring
        rw [he]
        apply hperiod.trans
        calc _ ≤ l^v*((H:ℝ)/l^(L+v)) := mul_le_mul_of_nonneg_right hqlog (by positivity)
             _ = _ := by rw [pow_add]; field_simp
    have hξ (p : BoxSlot 4) : ‖signedCoefficient p‖ ≤ (2:ℝ)^4 := by
      simpa only [signedCoefficient,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast] using
        (show ((4:ℕ).choose (p.1.val+1):ℝ) ≤ (2:ℝ)^4 by exact_mod_cast Nat.choose_le_two_pow 4 (p.1.val+1))
    rw [family_expansion (k:=4) (by decide) (mem_Ico.mp hxi).1 (by have := (mem_Ico.mp hxi).2; omega)]
    apply (norm_sum_le ..).trans
    calc _ ≤ ∑ _p∈P,(2:ℝ)^4*(H/l^L) := sum_le_sum (fun p hp => by
              rw [norm_mul]; exact mul_le_mul (hξ p) (hbox p hp) (norm_nonneg _) (by positivity))
         _ = ((P.card:ℝ)*(2:ℝ)^4)*(H/l^L) := by rw [sum_const,nsmul_eq_mul,mul_assoc]
         _ ≤ l^10*(H/l^L) := mul_le_mul_of_nonneg_right hfamily (by positivity)
         _ = _ := by change l^10*((H:ℝ)/l^L)=(H:ℝ)/l^A; dsimp only [L]; rw [pow_add]; field_simp

private theorem unit_weight_bound {q : ℕ} [NeZero q] (S : Finset ℕ) (hc : ∀ n∈S,n.Coprime q)
    (f : ℕ→ℂ) (v : ZMod q→ℂ) (hv : ∀ u, ‖v u‖ ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hprim : ∀ χ : DirichletCharacter ℂ q, ‖∑ n∈S,f n*χ.primitiveCharacter (n:ZMod χ.conductor)‖ ≤ B) :
    ‖∑ n∈S,f n*v (n:ZMod q)‖ ≤ q*B := by
  let χsum := fun χ : DirichletCharacter ℂ q => ∑ n∈S,f n*χ (n:ZMod q)
  have hχ (χ : DirichletCharacter ℂ q) : ‖χsum χ‖ ≤ B := by
    apply le_trans _ (hprim χ)
    apply le_of_eq
    apply congrArg norm
    apply sum_congr rfl
    intro n hn
    have he : χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q) := by
      simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime (hc n hn).isCoprime
    rw [he]
  let row := fun a : ZMod q => S.filter (fun n : ℕ => (n:ZMod q)=a)
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : Fintype.card (DirichletCharacter ℂ q)=q.totient := by
    simpa only [Nat.card_eq_fintype_card] using DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hrow (a : ZMod q) : ‖∑ n∈row a,f n‖ ≤ B := by
    by_cases hne : (row a).Nonempty
    · obtain ⟨m,hm⟩ := hne
      obtain ⟨hm',ha⟩ := mem_filter.mp hm
      have hua : IsUnit a := ha ▸ (ZMod.isUnit_iff_coprime m q).mpr (hc m hm')
      have hid : (∑ χ : DirichletCharacter ℂ q, χ a⁻¹*χsum χ)=(q.totient:ℂ)*∑ n∈row a,f n := by
        dsimp only [χsum,row]
        simp_rw [mul_sum]
        rw [sum_comm]
        simp_rw [mul_left_comm (_:ℂ) (f _),←mul_sum,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hua]
        rw [sum_filter,mul_sum]
        apply sum_congr rfl
        intro n _
        by_cases he : (n:ZMod q)=a
        · simp [he,mul_comm]
        · simp [he,Ne.symm he]
      have hsum : ‖∑ χ : DirichletCharacter ℂ q,χ a⁻¹*χsum χ‖ ≤ (q.totient:ℝ)*B := calc
        _ ≤ ∑ χ : DirichletCharacter ℂ q,‖χ a⁻¹*χsum χ‖ := norm_sum_le ..
        _ ≤ ∑ _χ : DirichletCharacter ℂ q,B := sum_le_sum (fun χ _ => by
             rw [norm_mul]
             exact (mul_le_mul (χ.norm_le_one _) (hχ χ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        _ = _ := by simp [hcard]
      rw [hid,norm_mul,Complex.norm_natCast] at hsum
      exact le_of_mul_le_mul_left hsum hφ
    · simpa only [not_nonempty_iff_eq_empty.mp hne,sum_empty,norm_zero] using hB
  have he : (∑ n∈S,f n*v (n:ZMod q))=∑ a : ZMod q,(∑ n∈row a,f n)*v a := by
    symm
    calc _ = ∑ a : ZMod q,∑ n∈row a,f n*v (n:ZMod q) := by
            apply sum_congr rfl
            intro a _
            rw [sum_mul]
            apply sum_congr rfl
            intro n hn
            rw [(mem_filter.mp hn).2]
         _ = _ := sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  rw [he]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _a : ZMod q,B := sum_le_sum (fun a _ => by
          rw [norm_mul]
          exact (mul_le_mul (hrow a) (hv a) (norm_nonneg _) hB).trans_eq (mul_one _))
       _ = _ := by simp

/-- Removing nonunit Mangoldt terms costs the logarithm of the modulus times the dyadic height, uniformly in all twist values. -/
theorem root_twist_from_primitive {N q : ℕ} (hq : 0 < q) (S : Finset ℕ) (hS : S ⊆ Ioc 0 N)
    (f : ℕ→ℂ) (hf : ∀ n∈S, ‖f n‖ ≤ ArithmeticFunction.vonMangoldt n) {B : ℝ} (hB : 0 ≤ B)
    (hχ : ∀ χ : DirichletCharacter ℂ q, ‖∑ n∈S,f n*χ.primitiveCharacter (n:ZMod χ.conductor)‖ ≤ B)
    {w : ℂ} (hw : ‖w‖=1) (hroot : w^q=1) :
    let V := (Nat.log 2 N:ℝ)*Real.log q
    ‖∑ n∈S,f n*w^n‖ ≤ q*(B+V)+V := by
  let : NeZero q := ⟨hq.ne'⟩
  let V := (Nat.log 2 N:ℝ)*Real.log q
  let U := S.filter (fun n => n.Coprime q)
  have hU : U ⊆ S := filter_subset ..
  have hV : 0 ≤ V := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hother (g : ℕ→ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) : ‖∑ n∈S \ U,f n*g n‖ ≤ V := calc
    _ ≤ ∑ n∈S \ U,‖f n*g n‖ := norm_sum_le ..
    _ ≤ ∑ n∈S \ U,ArithmeticFunction.vonMangoldt n := sum_le_sum (fun n hn => by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hg n)).trans (hf n (mem_sdiff.mp hn).1))
    _ ≤ ∑ n∈(Ioc 0 N).filter (fun n => ¬n.Coprime q),ArithmeticFunction.vonMangoldt n := sum_le_sum_of_subset_of_nonneg (by
        intro n hn
        obtain ⟨hs,hu⟩ := mem_sdiff.mp hn
        exact mem_filter.mpr ⟨hS hs,fun hc => hu (mem_filter.mpr ⟨hs,hc⟩)⟩) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ _ := ShortAPLongWindowAnalyticSupport.Conjectures.Goldbach.PacketRationalPeakExcess_aux.OAI.LargePrimeGaps.vonMangoldt_noncoprime_sum_le N hq
  have hprim (χ : DirichletCharacter ℂ q) : ‖∑ n∈U,f n*χ.primitiveCharacter (n:ZMod χ.conductor)‖ ≤ B+V := by
    let g := fun n : ℕ => χ.primitiveCharacter (n:ZMod χ.conductor)
    have h := sum_sdiff (f:=fun n => f n*g n) hU
    have he : (∑ n∈U,f n*g n)=(∑ n∈S,f n*g n)-(∑ n∈S \ U,f n*g n) := by rw [←h]; abel
    change ‖∑ n∈U,f n*g n‖ ≤ _
    rw [he]
    exact (norm_sub_le ..).trans (add_le_add (hχ χ) (hother g (fun _ => χ.primitiveCharacter.norm_le_one _)))
  let v := fun u : ZMod q => w^u.val
  have hv (u : ZMod q) : ‖v u‖ ≤ 1 := by dsimp only [v]; rw [norm_pow,hw,one_pow]
  have he (n : ℕ) : v (n:ZMod q)=w^n := by
    dsimp only [v]; rw [ZMod.val_natCast]
    have h := congrArg (fun a : ℕ => w^a) (Nat.mod_add_div n q)
    change w^(_+_)=w^n at h
    rwa [pow_add,pow_mul,hroot,one_pow,mul_one] at h
  have hcut := unit_weight_bound U (fun n hn => (mem_filter.mp hn).2) f v hv (add_nonneg hB hV) hprim
  simp_rw [he] at hcut
  change ‖∑ n∈S,f n*w^n‖ ≤ _
  rw [←sum_sdiff (f:=fun n => f n*w^n) hU]
  exact (norm_add_le ..).trans ((add_le_add (hother (fun n => w^n) (fun n => by rw [norm_pow,hw,one_pow])) hcut).trans_eq (add_comm ..))

private theorem log_divisor_mass (A v : ℕ) : ∀ᶠ X : ℕ in Filter.atTop, ∀ q H : ℕ,
    (q:ℝ) ≤ (Real.log X)^v → (X:ℝ)^(1/3:ℝ) ≤ H → (Nat.log 2 (3*X):ℝ)*Real.log q ≤ H/(Real.log X)^A := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hn.eventually (ThinBoundary.eventual_log_power (A+2) (1/3) 6 (by norm_num)),
    hn.eventually (ThinBoundary.eventual_log_power v 1 1 (by norm_num)),
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 4,Filter.eventually_ge_atTop (3:ℕ)]
    with X hg hqcap hl hX
  intro q H hq hH
  let l := Real.log (X:ℝ)
  change 4 ≤ l at hl
  have hlp : 0 < l := by linarith
  have hqX : (q:ℝ) ≤ X := hq.trans (by simpa only [one_mul,Real.rpow_one] using hqcap)
  have hqlog := MinorArcs.log_mono_nat (show q ≤ X by exact_mod_cast hqX)
  have hlog : Real.log ((3*X:ℕ):ℝ) ≤ 2*l := MinorArcs.log_three_mul hX
  have hlog2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcut : (Nat.log 2 (3*X):ℝ) ≤ 6*l := by
    rw [←Real.natFloor_logb_natCast]
    apply (Nat.floor_le (div_nonneg (Real.log_natCast_nonneg _) (by linarith : 0 ≤ Real.log 2))).trans
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    linarith only [hlog,hlp,mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ 6*l)]
  apply (le_div_iff₀ (pow_pos hlp A)).mpr
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hcut hqlog (Real.log_natCast_nonneg _) (by positivity)) (pow_nonneg hlp.le A)).trans
  calc _ = 6*l^(A+2) := by change 6*l*l*l^A=_; rw [pow_add]; ring
       _ ≤ _ := hg.trans hH

/-- The large fixed logarithmic twist has arbitrary savings for the Mangoldt weight at all small rational phases. -/
theorem high_rational_mangoldt (A b v c : ℕ) : ∃ K : ℕ, ∀ᶠ X : ℕ in Filter.atTop,
    ∀ H : ℕ, (X:ℝ)^(1/3:ℝ) ≤ H → H ≤ X → RootScale b X H → ∀ T : ℝ,
    (X:ℝ)/H*(Real.log X)^K ≤ |T| → |T| ≤ (X:ℝ)*Real.sqrt X → |T| ≤ ((X:ℝ)/H)^2*(Real.log X)^c →
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ 3*X/(Real.log X)^A ∧ ∀ x∈Ico X (2*X), x∉E → ∀ t ≤ H,
      ∀ w : ℂ, ‖w‖=1 → RationalArcs.smallOrder X w v →
      ‖∑ n∈Ioc x (x+t), (ArithmeticFunction.vonMangoldt n:ℂ)*w^n*LogTwist.weight T n‖ ≤ H/(Real.log X)^A := by
  let P := A+v+3
  obtain ⟨K,hK⟩ := high_primitive_mangoldt P b v c
  refine ⟨K,?_⟩
  filter_upwards [hK,log_divisor_mass P v,(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 4]
    with X hprim hmass hlog
  intro H hlo hHX hr T hT hThi hcap
  let l := Real.log (X:ℝ)
  change 4 ≤ l at hlog
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  obtain ⟨E,hE,hrow⟩ := hprim H hlo hHX hr T hT hThi hcap
  refine ⟨E,hE.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hlp _) (pow_le_pow_right₀ hl1 (by dsimp only [P]; omega))),?_⟩
  intro x hx hgood t ht w hw horder
  obtain ⟨q,hq,hqlog,hroot⟩ := horder
  let : NeZero q := ⟨hq.ne'⟩
  let f := fun n : ℕ => (ArithmeticFunction.vonMangoldt n:ℂ)*LogTwist.weight T n
  have hχ (χ : DirichletCharacter ℂ q) :
      ‖∑ n∈Ioc x (x+t), f n*χ.primitiveCharacter (n:ZMod χ.conductor)‖ ≤ H/l^P := by
    have hcp := Nat.pos_of_ne_zero χ.conductor_ne_zero
    have hχp : χ.primitiveCharacter∈ShortAP.primitiveChars χ.conductor := by
      simp [ShortAP.primitiveChars,χ.conductor_ne_zero,χ.primitiveCharacter_isPrimitive]
    have hh := hrow x hx hgood t ht χ.primitiveCharacter hcp hχp ((Nat.cast_le.mpr (Nat.le_of_dvd hq χ.conductor_dvd_level)).trans hqlog)
    apply le_trans _ hh
    apply le_of_eq
    apply congrArg norm
    apply sum_congr rfl
    intro n _
    dsimp only [f]; ring
  have hsub : Ioc x (x+t) ⊆ Ioc 0 (3*X) := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    have hh := (mem_Ico.mp hx).2
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have h := root_twist_from_primitive hq _ hsub f (fun n _ => by
    simp only [f,norm_mul,show ‖LogTwist.weight T n‖=1 from LogTwist.unit _,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,le_refl])
    (by positivity : 0 ≤ (H:ℝ)/l^P) hχ hw hroot
  let a := (H:ℝ)/l^P
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hV := hmass q H hqlog hlo
  have hef : (∑ n∈Ioc x (x+t), (ArithmeticFunction.vonMangoldt n:ℂ)*w^n*LogTwist.weight T n) = ∑ n∈Ioc x (x+t),f n*w^n := by
    apply sum_congr rfl; intro n _; dsimp only [f]; ring
  rw [hef]
  apply h.trans
  calc _ ≤ l^v*(a+a)+a := add_le_add (mul_le_mul hqlog (add_le_add le_rfl hV) (by positivity) (pow_nonneg hlp.le _)) hV
       _ ≤ (3*l^v)*a := by linarith only [le_mul_of_one_le_left ha (one_le_pow₀ hl1 (n:=v))]
       _ ≤ (l^3*l^v)*a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
            have h := pow_le_pow_right₀ hl1 (by norm_num : 1 ≤ 3)
            rw [pow_one] at h; linarith : 3 ≤ l^3) (pow_nonneg hlp.le _)) ha
       _ = _ := by change (l^3*l^v)*((H:ℝ)/l^P)=(H:ℝ)/l^A; dsimp only [P]; rw [pow_add l (A+v) 3,pow_add]; field_simp

private theorem cramer_high_twist (A b c : ℕ) : ∃ K : ℕ, ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ,
    (X:ℝ)^(1/3:ℝ) ≤ H → H ≤ X → ∀ T : ℝ, (X:ℝ)/H*(Real.log X)^K ≤ |T| → |T| ≤ (X:ℝ)*Real.sqrt X →
    |T| ≤ ((X:ℝ)/H)^2*(Real.log X)^c → ∃ E : Finset ℕ, (E.card:ℝ) ≤ X/(Real.log X)^A ∧
      ∀ x∈Ico X (2*X), x∉E → ∀ t ≤ H, ∀ w : ℂ, ‖w‖=1 → RationalArcs.smallOrder X w b →
      ‖∑ n∈Ioc x (x+t), (cramerWeight X n:ℂ)*w^n*LogTwist.weight T n‖ ≤ H/(Real.log X)^A := by
  let P := A+(c+2)
  obtain ⟨K,hK⟩ := MovingArcs.high_phase_exceptions P ((P+6)+b) (P+7)
  refine ⟨K+1,?_⟩
  filter_upwards [hK,MinorArcs.cramer_deep_minor P,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 8,
    Filter.eventually_ge_atTop (2:ℕ)] with X hbad hmodel hlog hX
  intro H hlo hHX T hT hThi hmax
  let l := Real.log (X:ℝ)
  let R := T/(2*Real.pi)
  change 8 ≤ l at hlog
  have hlp : 0 < l := by linarith
  have hx : 0 < X := by omega
  have hxr : 0 < (X:ℝ) := by exact_mod_cast hx
  have hh : 0 < H := by exact_mod_cast (Real.rpow_pos_of_pos hxr (1/3:ℝ)).trans_le hlo
  have hR : |R|=|T|/(2*Real.pi) := (abs_div T _).trans (by rw [abs_of_pos (by positivity : 0 < 2*Real.pi)])
  have hRL : (X:ℝ)/H*l^K ≤ |R| := by
    rw [hR]; apply (le_div_iff₀ (by positivity)).mpr
    have hc : 2*Real.pi ≤ l := by linarith [Real.pi_le_four]
    change (X:ℝ)/H*l^(K+1) ≤ |T| at hT
    rw [pow_succ] at hT
    linarith only [hT,mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (X:ℝ)/H*l^K)]
  have hRU : |R| ≤ (X:ℝ)*Real.sqrt X := by
    rw [hR]; exact (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans hThi
  let E := (Ico X (2*X)).filter (fun x : ℕ => MinorArcs.nearRational X H ((P+6)+b) (P+7) (MinorArcs.phase (R/(x:ℝ))))
  refine ⟨E,(hbad H hlo hHX R hRL hRU).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg X) (pow_pos hlp _) (pow_le_pow_right₀ (by linarith : 1 ≤ l) (by dsimp only [P]; omega))),?_⟩
  intro x hxi he t ht w hw horder
  have heq : LogTwist.e (T/x)=MinorArcs.phase (R/(x:ℝ)) := (LogTwist.e_turns _).trans (by dsimp only [R]; congr 1; ring)
  have hfar : ¬MinorArcs.nearRational X H (P+6) (P+7) (w*LogTwist.e (T/x)) := by
    intro h
    have hn := LogTwist.rational_translate hw horder h
    rw [heq] at hn
    exact he (mem_filter.mpr ⟨hxi,hn⟩)
  let f := fun n : ℕ => (cramerWeight X n:ℂ)
  have hs (s : ℕ) (h : s ≤ t) : ‖∑ n∈Ioc x (x+s),f n*(w*LogTwist.e (T/x))^n‖ ≤ H/l^P :=
    hmodel H hlo hHX x s (h.trans ht) (w*LogTwist.e (T/x)) (by rw [norm_mul,hw,LogTwist.unit,one_mul]) hfar
  have hv := LogTwist.transfer_from_linear (hx:=hx.trans_le (mem_Ico.mp hxi).1) ht f T (by positivity) hs
  have hcurv := curvature_budget hh hx (mem_Ico.mp hxi).1 c (by change 3 ≤ l; linarith) hmax
  exact hv.trans ((mul_le_mul_of_nonneg_left hcurv (by positivity : 0 ≤ (H:ℝ)/l^P)).trans_eq (by
    change (H:ℝ)/l^(A+(c+2))*l^(c+2)=H/l^A
    rw [pow_add l A (c+2)]; field_simp))

/-- For every fixed permissible logarithmic frequency there is one exceptional set for all prefixes and rational roots. -/
theorem fixed_log_twists (A b v c : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in Filter.atTop,
    ∀ H : ℕ, (X:ℝ)^(17/36:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) → RootScale b X H →
    ∀ T : ℝ, |T| ≤ ((X:ℝ)/H)^2*(Real.log X)^c → ∃ E : Finset ℕ, (E.card:ℝ) ≤ D*X/(Real.log X)^A ∧
      ∀ x∈Ico X (2*X),x∉E → ∀ t ≤ H, ∀ w : ℂ, ‖w‖=1 → RationalArcs.smallOrder X w v →
      ‖∑ n∈Ioc x (x+t), ((ArithmeticFunction.vonMangoldt n-cramerWeight X n:ℝ):ℂ)*w^n*LogTwist.weight T n‖ ≤ H/(Real.log X)^A := by
  let P := A+1
  obtain ⟨J,hJ⟩ := high_rational_mangoldt P b v c
  obtain ⟨K,hK⟩ := cramer_high_twist P v c
  obtain ⟨D,hD,S,hmoder⟩ := LogTwist.moderate_log_twists A v (max J K)
  refine ⟨max D 4,lt_of_lt_of_le hD (le_max_left ..),?_⟩
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hJ,hK,Filter.eventually_ge_atTop (max S 2),hn.eventually (ThinBoundary.eventual_log_power c (1/6) 1 (by norm_num)),
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 4] with X hΛ hC hX hsmall hlog
  intro H hlo hup hr T hT
  let l := Real.log (X:ℝ)
  change 4 ≤ l at hlog
  have hl1 : 1 ≤ l := by linarith
  have hlp : 0 < l := by linarith
  have hX' := le_of_max_le_right hX
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hxp : 0 < (X:ℝ) := by linarith
  have hlo' := (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/3:ℝ) ≤ 17/36)).trans hlo
  have hh := (Real.rpow_pos_of_pos hxp _).trans_le hlo'
  have hXupper : (X:ℝ)^(3/4:ℝ) ≤ (X:ℝ) := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3/4:ℝ) ≤ 1)
  have hHX : H ≤ X := by exact_mod_cast hup.trans hXupper
  by_cases h : (X:ℝ)/H*l^(max J K) ≤ |T|
  · have hTsmall : |T| ≤ (X:ℝ)*Real.sqrt X := by
      apply hT.trans
      have hraw : (X:ℝ)/H ≤ (X:ℝ)^(2/3:ℝ) := (div_le_iff₀ hh).mpr (calc
        _ = (X:ℝ)^(2/3:ℝ)*(X:ℝ)^(1/3:ℝ) := by rw [←Real.rpow_add hxp]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo' (by positivity))
      have hpow : l^c ≤ (X:ℝ)^(1/6:ℝ) := by simpa only [one_mul] using hsmall
      calc _ ≤ ((X:ℝ)^(2/3:ℝ))^2*(X:ℝ)^(1/6:ℝ) := mul_le_mul (pow_le_pow_left₀ (by positivity) hraw 2) hpow (pow_nonneg hlp.le _) (by positivity)
           _ = (X:ℝ)^(3/2:ℝ) := by rw [←Real.rpow_two,←Real.rpow_mul hxp.le,←Real.rpow_add hxp]; norm_num
           _ = _ := by rw [Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hxp,Real.rpow_one]
    obtain ⟨B,hB,hB'⟩ := hΛ H hlo' hHX hr T ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (le_max_left J K)) (div_nonneg hxp.le hh.le)).trans h) hTsmall hT
    obtain ⟨C,hcount,hC'⟩ := hC H hlo' hHX T ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (le_max_right J K)) (div_nonneg hxp.le hh.le)).trans h) hTsmall hT
    refine ⟨B ∪ C,?_,?_⟩
    · have he : ((B ∪ C).card:ℝ) ≤ (B.card:ℝ)+C.card := by exact_mod_cast card_union_le B C
      apply he.trans ((add_le_add hB hcount).trans _)
      change 3*(X:ℝ)/l^P+X/l^P ≤ max D 4*X/l^A
      rw [show 3*(X:ℝ)/l^P+X/l^P=4*X/l^P by ring]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_right D 4) hxp.le) (pow_pos hlp A) (pow_le_pow_right₀ hl1 (by dsimp only [P]; omega))
    · intro x hx he t ht w hw horder
      have hm := hB' x hx (fun hbad => he (mem_union_left _ hbad)) t ht w hw horder
      have hc := hC' x hx (fun hbad => he (mem_union_right _ hbad)) t ht w hw horder
      simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib]
      apply (norm_sub_le ..).trans ((add_le_add hm hc).trans _)
      change (H:ℝ)/l^P+H/l^P ≤ H/l^A
      calc _ = (H:ℝ)/l^A*(2/l) := by dsimp only [P]; rw [pow_succ]; ring
           _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hlp).mpr (by linarith))
  · obtain ⟨B,hB,hgood⟩ := hmoder X H (le_of_max_le_left hX) hX' hlo hup
    have hT' : |T| * H ≤ (X:ℝ)*l^(max J K) := by
      have he := mul_le_mul_of_nonneg_right (le_of_not_ge h) hh.le
      exact he.trans_eq (by field_simp)
    exact ⟨B,hB.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left D 4) hxp.le) (pow_nonneg hlp.le _)),
      fun x hx he t ht w hw ho => hgood x hx he t ht w hw ho T hT'⟩

/-- Large additive sums fitting a single inverse-coordinate phase occupy very few separated starts. -/
theorem structured_exception_bound (A b c V : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in Filter.atTop,
    ∀ H : ℕ, (X:ℝ)^(17/36:ℝ) ≤ H → RootScale b X H → ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log X)^c →
    ∀ T : ℝ, |T| ≤ ((X:ℝ)/H)^2*(Real.log X)^c → ∀ F ⊆ Ico X (2*X), MinorArcs.Spectrum.Separated H F →
    ∀ z : ℕ→ℂ, (∀ x∈F, ‖z x‖=1 ∧ ‖(z x)^q-Complex.exp (Complex.I*((T/(x:ℝ):ℝ):ℂ))‖ ≤ (Real.log X)^c/H) →
    (∀ x∈F, ∃ t ≤ H, (H:ℝ)/(Real.log X)^A ≤ ‖∑ n∈Ioc x (x+t), ((ArithmeticFunction.vonMangoldt n-cramerWeight X n:ℝ):ℂ)*(z x)^n‖) →
    (H:ℝ)*(F.card-1:ℕ) ≤ D*X/(Real.log X)^V := by
  let P := A+(c+3)+V+2
  obtain ⟨D,hD,hfixed⟩ := fixed_log_twists P (b+1) c (c+1)
  refine ⟨D,hD,?_⟩
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hfixed,hn.eventually (ThinBoundary.eventual_log_power b (1/4) 2 (by norm_num)),
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 8,Filter.eventually_ge_atTop (2:ℕ)] with X hfixed hg hl hX
  intro H hlo hr q hq hqcap T hT F hF hsep z hphase hlarge
  let l := Real.log (X:ℝ)
  let τ := T/(q:ℝ)
  let f := fun n : ℕ => ((ArithmeticFunction.vonMangoldt n-cramerWeight X n:ℝ):ℂ)
  let B := (2*(H:ℝ))/l^P
  change 8 ≤ l at hl
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hx : 0 < X := by omega
  have hxr : 0 < (X:ℝ) := by exact_mod_cast hx
  have hhr := (Real.rpow_pos_of_pos hxr _).trans_le hlo
  have hh : 0 < H := by exact_mod_cast hhr
  have hH2 : (H:ℝ) ≤ ((2*H:ℕ):ℝ) := by push_cast; linarith
  have hR : RootScale (b+1) X (2*H) := by
    constructor
    · exact hr.1.trans (mul_le_mul hH2 (pow_le_pow_right₀ hl1 (by omega : b ≤ b+1)) (pow_nonneg hlp.le _) (Nat.cast_nonneg _))
    · push_cast
      rw [pow_succ]
      have h := mul_le_mul_of_nonneg_left hr.2 (by norm_num : (0:ℝ) ≤ 2)
      linarith only [h,mul_le_mul_of_nonneg_right (by change 8 ≤ l at hl; linarith : (2:ℝ) ≤ Real.log X)
        (mul_nonneg (Real.sqrt_nonneg (X:ℝ)) (pow_nonneg (Real.log_natCast_nonneg X) b))]
  have hup : ((2*H:ℕ):ℝ) ≤ (X:ℝ)^(3/4:ℝ) := by
    push_cast
    calc _ ≤ Real.sqrt X*(2*l^b) := (mul_le_mul_of_nonneg_left hr.2 (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by change 2*(Real.sqrt X*l^b)=_; ring)
         _ ≤ Real.sqrt X*(X:ℝ)^(1/4:ℝ) := mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg (X:ℝ))
         _ = _ := by rw [Real.sqrt_eq_rpow,←Real.rpow_add hxr]; norm_num
  have hτ : |τ| ≤ |T| := by dsimp only [τ]; rw [abs_div,show |(q:ℝ)|=(q:ℝ) from abs_of_nonneg (Nat.cast_nonneg q)]; exact div_le_self (abs_nonneg _) (by exact_mod_cast hq)
  have hcap : |τ| ≤ ((X:ℝ)/(2*H:ℕ))^2*l^(c+1) := by
    apply (hτ.trans hT).trans
    push_cast
    change ((X:ℝ)/H)^2*l^c ≤ ((X:ℝ)/(2*H))^2*l^(c+1)
    rw [pow_succ l c]
    have he : ((X:ℝ)/H)^2*l^c=((X:ℝ)/(2*H))^2*l^c*4 := by ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right (by linarith : (4:ℝ) ≤ l) (mul_nonneg (sq_nonneg ((X:ℝ)/(2*H))) (pow_nonneg hlp.le c))]
  obtain ⟨bad,hbad,hgood⟩ := hfixed (2*H) (hlo.trans hH2) hup hR τ hcap
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hbudget : (2*B)*l^(c+3) < (H:ℝ)/l^A := by
    calc _ = ((H:ℝ)/l^A)*(4/l^(V+2)) := by dsimp only [B,P]; rw [show A+(c+3)+V+2=A+(c+3)+(V+2) by omega,pow_add l (A+(c+3)) (V+2),pow_add l A (c+3)]; field_simp; norm_num
         _ < _ := mul_lt_of_lt_one_right (div_pos hhr (pow_pos hlp _)) ((div_lt_one (pow_pos hlp _)).mpr (by
            have he := pow_le_pow_right₀ hl1 (by omega : 1 ≤ V+2)
            rw [pow_one] at he; linarith))
  have pick (x : ℕ) (hxF : x∈F) : ∃ w : ℂ, ‖w‖=1 ∧ w^q=1 ∧ ∃ t ≤ H,2*B < ‖∑ n∈Ioc x (x+t),f n*w^n*LogTwist.weight τ n‖ := by
    by_contra! h
    obtain ⟨t,ht,hhit⟩ := hlarge x hxF
    have hxl := (mem_Ico.mp (hF hxF)).1
    have hvar := LogTwist.transfer_to_log_twist (hx:=hx.trans_le hxl) ht hq f (hphase x hxF).1
      (T:=T) (ρ:=l^c/H) (B:=2*B) (by positivity) (by positivity) (hphase x hxF).2
      (fun w hw he j hj => h w hw he j (hj.trans ht))
    have hcur := curvature_budget hh hx hxl c (by change 3 ≤ l; linarith) (hτ.trans hT)
    have hlin : (H:ℝ)*(2*(l^c/H)/q) ≤ 2*l^c := by
      calc _ ≤ (H:ℝ)*(2*(l^c/H)) := mul_le_mul_of_nonneg_left (div_le_self (by positivity) (by exact_mod_cast hq : (1:ℝ) ≤ q)) hhr.le
           _ = _ := by field_simp
    have hcost : 1+(H:ℝ)*(2*(l^c/H)/q+|τ| * (((H:ℝ)+1)/(x:ℝ)^2)) ≤ l^(c+3) := by
      change 1+(H:ℝ)*(|τ| * (((H:ℝ)+1)/(x:ℝ)^2)) ≤ l^(c+2) at hcur
      have hpow := pow_le_pow_right₀ hl1 (by omega : c ≤ c+2)
      rw [show c+3=(c+2)+1 by omega,pow_succ l (c+2)]
      linarith only [hcur,hlin,mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ l by linarith) (pow_nonneg hlp.le (c+2)),hpow]
    exact (not_le_of_gt hbudget) (hhit.trans (hvar.trans (mul_le_mul_of_nonneg_left hcost (by positivity))))
  let w := fun x => if hx : x∈F then (pick x hx).choose else (1:ℂ)
  let g := fun x n : ℕ => f n*(w x)^n*LogTwist.weight τ n
  have info (x : ℕ) (hx : x∈F) : ‖w x‖=1 ∧ (w x)^q=1 ∧ ∃ t ≤ H, 2*B < ‖∑ n∈Ioc x (x+t),g x n‖ := by
    simpa only [g,w,dite_eq_left hx] using (pick x hx).choose_spec
  have he := MinorArcs.Spectrum.separated_prefix_exceptions F bad hF hsep g (fun x hx => (info x hx).2.2)
    (fun x hx y hy hnot j hj => by
      have hh := hgood y hy hnot j hj (w x) (info x hx).1 ⟨q,hq,hqcap,(info x hx).2.1⟩
      simpa only [g,f,B,Nat.cast_mul,Nat.cast_ofNat] using hh)
  have hcount : (H:ℝ)*(F.card-1:ℕ) ≤ bad.card := by exact_mod_cast he
  exact hcount.trans
    (hbad.trans (div_le_div_of_nonneg_left (mul_nonneg hD.le hxr.le) (pow_pos hlp _) (pow_le_pow_right₀ hl1 (by dsimp only [P]; omega))))

/-- A common bounded bilinear box cannot account for many separated failures of the Mangoldt approximation. -/
theorem dyadic_exclusion (A B b : ℕ) : ∀ᶠ X : ℕ in Filter.atTop, ∀ H M : ℕ,
    (X:ℝ)^(17/36:ℝ) ≤ H → H ≤ X → RootScale b X H → (X:ℝ)^(1/200:ℝ) ≤ M → (M:ℝ) ≤ (X:ℝ)^(4/9:ℝ) →
    ∀ E ⊆ Ico X (2*X), MinorArcs.Spectrum.Separated (4*H) E → ((X:ℝ)/H)/(Real.log X)^A ≤ E.card →
    ∀ z : ℕ→ℂ, (∀ x,‖z x‖=1) → (∀ x∈E, ∃ t ≤ H, (H:ℝ)/(Real.log X)^A ≤
      ‖∑ n∈Ioc x (x+t),((ArithmeticFunction.vonMangoldt n-cramerWeight X n:ℝ):ℂ)*(z x)^n‖) →
    ∀ t : ℕ→ℕ, (∀ x∈E,t x ≤ H) → ∀ α β : ℕ→ℂ, (∀ a∈Ico M (2*M),‖α a‖ ≤ (Real.log X)^B) →
    (∀ n,‖β n‖ ≤ (Real.log X)^B) → (∀ x∈E,(H:ℝ)/(Real.log X)^A ≤ ‖MinorArcs.Spectrum.dyadicConvolution α β M x (t x) (z x)‖) → False := by
  obtain ⟨K,hK⟩ := MinorArcs.Spectrum.bounded_dyadic_inverse A B
  obtain ⟨D,hD,hbad⟩ := structured_exception_bound A b K (K+2)
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hK,hbad,hn.eventually (ThinBoundary.eventual_log_power (b+K) (1/2) 4 (by norm_num)),
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop (max 4 (4*D)),Filter.eventually_ge_atTop (2:ℕ)]
    with X hstruct hbad hsmall hlog hX
  intro H M hlo hHX hr hMl hMh E hE hs hnum z hz hfail t ht α β hα hβ hhit
  let l := Real.log (X:ℝ)
  have hl : 4 ≤ l := le_of_max_le_left hlog
  have hlD : 4*D ≤ l := le_of_max_le_right hlog
  have hlp : 0 < l := by linarith
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hh := (Real.rpow_pos_of_pos hx _).trans_le hlo
  obtain ⟨q,hq,hqcap,T,hT,F,hFE,hcount,hphase⟩ := hstruct H M hlo hHX hMl hMh E hE hs hnum z hz t ht α β hα hβ hhit
  have hsep : MinorArcs.Spectrum.Separated H F := by
    intro x hx y hy hxy
    have h := hs x (hFE hx) y (hFE hy) hxy
    omega
  have hthin := hbad H hlo hr q hq hqcap T hT F (hFE.trans hE) hsep z
    (fun x hx => ⟨hz x,hphase x hx⟩) (fun x hx => hfail x (hFE hx))
  have hsqr := Real.sq_sqrt hx.le
  have hhead : (H:ℝ)*l^K ≤ X/4 := calc
    _ ≤ (Real.sqrt X*l^b)*l^K := mul_le_mul_of_nonneg_right hr.2 (pow_nonneg hlp.le _)
    _ = Real.sqrt X*(4*l^(b+K))/4 := by rw [pow_add]; ring
    _ ≤ Real.sqrt X*Real.sqrt X/4 := by
         apply div_le_div_of_nonneg_right _ (by norm_num)
         exact mul_le_mul_of_nonneg_left (by simpa only [←Real.sqrt_eq_rpow] using hsmall) (Real.sqrt_nonneg _)
    _ = _ := by rw [←sq,hsqr]
  have htail : ((H:ℝ)*(F.card-1:ℕ))*l^K ≤ X/4 := calc
    _ ≤ (D*X/l^(K+2))*l^K := mul_le_mul_of_nonneg_right hthin (pow_nonneg hlp.le _)
    _ = (X:ℝ)*(D/l^2) := by rw [pow_add]; field_simp
    _ ≤ (X:ℝ)*(1/4) := mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos hlp)).mpr (by
          nlinarith only [hlD,hl,mul_le_mul_of_nonneg_right (show 1 ≤ l by linarith) hlp.le])) hx.le
    _ = _ := by ring
  have hcards : (F.card:ℝ) ≤ ((F.card-1:ℕ):ℝ)+1 := by exact_mod_cast (show F.card ≤ F.card-1+1 by omega)
  have htotal := (div_le_iff₀ hh).mp hcount
  change (X:ℝ) ≤ (l^K*F.card)*H at htotal
  linarith only [htotal,hhead,htail,mul_le_mul_of_nonneg_right hcards (mul_nonneg hh.le (pow_nonneg hlp.le K)),hx]

private theorem clip_group_point {X k n : ℕ} (hX : 3 ≤ X) (hn : n ≤ 3*X) (U : ℕ) {j : ℕ} (b : Choice j)
    (S F : Finset (↥(blockIndices j))) (hS : S.card ≤ 2*k) (hF : F.card ≤ 2*k) {T : ℝ} (hT : 0 < T) (both : Bool) :
    let α := groupFactor U b S
    let β := groupFactor U b F
    let β' := if both then MinorArcs.clipCoefficient β T else β
    let r := (2*k)*(2*k)
    |(α*β) n-(MinorArcs.clipCoefficient α T*β') n| ≤ (162*(Real.log X)^4/T)*(((ArithmeticFunction.zeta^(r+r+1)) n:ℕ):ℝ) := by
  let α := groupFactor U b S
  let β := groupFactor U b F
  let α' := MinorArcs.clipCoefficient α T
  let β' := if both then MinorArcs.clipCoefficient β T else β
  let r := (2*k)*(2*k)
  let τ := fun m : ℕ => ((ArithmeticFunction.zeta^r) m:ℕ)
  let W := (3*Real.log X)^2
  have hl : 1 ≤ Real.log (X:ℝ) := (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < X by omega))).mpr (Real.exp_one_lt_three.le.trans (by exact_mod_cast hX))
  have hW : 1 ≤ W := one_le_pow₀ (by linarith : 1 ≤ 3*Real.log X)
  have h' (f : ArithmeticFunction ℝ) (m : ℕ) (h : |f m|^2 ≤ (τ m:ℝ)*W) : |f m| ≤ (τ m:ℝ)*W := by
    rcases Nat.eq_zero_or_pos (τ m) with ht | ht
    · rw [ht,Nat.cast_zero,zero_mul] at h ⊢; by_contra! hp; exact (not_lt_of_ge h) (sq_pos_of_pos hp)
    · have hu := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ τ m by exact_mod_cast ht) hW
      by_cases h₁ : |f m| ≤ 1
      · exact h₁.trans hu
      · apply le_trans _ h
        nlinarith only [mul_nonneg (abs_nonneg (f m)) (sub_nonneg.mpr (le_of_not_ge h₁))]
  have hα (m : ℕ) (hm : m ≤ 3*X) : |α m|^2 ≤ (τ m:ℝ)*W := group_square_bound hX hm U b S hS
  have hβ (m : ℕ) (hm : m ≤ 3*X) : |β m|^2 ≤ (τ m:ℝ)*W := group_square_bound hX hm U b F hF
  have hclip (m : ℕ) : |α' m| ≤ |α m| := by
    change |if |α m| ≤ T then α m else 0| ≤ |α m|
    split <;> simp
  have htail (m : ℕ) : |β m-β' m| ≤ |β m|^2/T := by
    cases both
    · simp only [β',Bool.false_eq_true,ite_false,sub_self,abs_zero]; positivity
    · exact MinorArcs.clip_tail β T m hT
  have hne (d : ℕ) (hd : d∈n.divisors) :
      |α d*β (n/d)-α' d*β' (n/d)| ≤ (162*(Real.log X)^4/T)*((τ d:ℝ)*(τ (n/d):ℝ)) := by
    have hdX := (Nat.divisor_le hd).trans hn
    have hmX := (Nat.div_le_self n d).trans hn
    have he : α d*β (n/d)-α' d*β' (n/d)=(α d-α' d)*β (n/d)+α' d*(β (n/d)-β' (n/d)) := by ring
    rw [he]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    calc _ ≤ ((τ d:ℝ)*W/T)*((τ (n/d):ℝ)*W)+((τ d:ℝ)*W)*((τ (n/d):ℝ)*W/T) := add_le_add (mul_le_mul ((MinorArcs.clip_tail α T d hT).trans (div_le_div_of_nonneg_right (hα d hdX) hT.le))
               (h' β _ (hβ _ hmX)) (abs_nonneg _) (by dsimp only [W]; positivity))
             (mul_le_mul ((hclip d).trans (h' α _ (hα _ hdX))) ((htail _).trans (div_le_div_of_nonneg_right (hβ _ hmX) hT.le)) (abs_nonneg _) (by dsimp only [W]; positivity))
         _ = _ := by dsimp only [W]; ring
  change |(α*β) n-(α'*β') n| ≤ _
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun d m => α d*β m),
    Nat.sum_divisorsAntidiagonal (fun d m => α' d*β' m),←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum hne).trans _)
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (Nat.cast_le.mpr (divisor_order_mono (Nat.le_succ (r+r)) n))
  apply le_of_eq
  rw [pow_add,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun d m => (ArithmeticFunction.zeta^r) d*(ArithmeticFunction.zeta^r) m),Nat.cast_sum]
  simp only [τ,Nat.cast_mul]

private theorem divisor_moment_budget (A r d : ℕ) (C : ℝ) (hC : 0 ≤ C) : ∀ᶠ X : ℕ in Filter.atTop,
    let l := Real.log (X:ℝ)
    (∑ n∈Ioc 0 (3*X),(C*l^d/l^(2*A+r+d+1))*(((ArithmeticFunction.zeta^(r+1)) n:ℕ):ℝ)) ≤ X/l^(2*A) := by
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 2 (3*C*(3:ℝ)^r)),
    Filter.eventually_ge_atTop (3:ℕ)] with X hL hX
  let l := Real.log (X:ℝ)
  have hl : 2 ≤ l := le_of_max_le_left hL
  have hlp : 0 < l := by linarith
  have hc : 3*C*(3:ℝ)^r ≤ l := le_of_max_le_right hL
  have hs := Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337.DivisorSquareMean.sum_zeta_pow_le_harmonic r (3*X)
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] at hs
  have he : (harmonic (3*X):ℝ) ≤ 3*l := (harmonic_le_one_add_log _).trans (by have h := MinorArcs.log_three_mul hX; change _ ≤ 2*l at h; linarith)
  have hz := Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337.DivisorSquareMean.real_harmonic_nonneg (3*X)
  dsimp only
  rw [←mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz he r) (by positivity))) (by positivity : 0 ≤ C*l^d/l^(2*A+r+d+1)))
  calc _ = ((X:ℝ)/l^(2*A))*(3*C*(3:ℝ)^r/l) := by rw [pow_succ l (2*A+r+d),pow_add l (2*A+r) d,pow_add l (2*A) r,mul_pow]; field_simp
       _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hlp).mpr hc)

/-- Heavy coefficients on both sides of any fixed box can be removed on a common set of starting points. -/
theorem group_truncation (A k : ℕ) : ∃ p : ℕ, ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ, 0 < H → H ≤ X →
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ X/(Real.log X)^A ∧ ∀ x∈Ico X (2*X), x∉E → ∀ t ≤ H,
    ∀ (U : ℕ) (j : Fin k) (b : Choice j.val) (S : Finset (↥(blockIndices j.val))) (both : Bool),
    let l := Real.log (X:ℝ)
    let α := groupFactor U b S
    let β := groupFactor U b ((blockIndices j.val).attach \ S)
    let g := MinorArcs.clipCoefficient α (l^p)*(if both then MinorArcs.clipCoefficient β (l^p) else β)
    (∑ n∈Ioc x (x+t),|boxProduct U j.val b n-g n|) ≤ H/l^A := by
  let r := (2*k)*(2*k)
  let p := 2*A+(r+r)+4+1
  refine ⟨p,?_⟩
  filter_upwards [divisor_moment_budget A (r+r) 4 162 (by norm_num),Filter.eventually_ge_atTop (3:ℕ)] with X hmass hX
  intro H hH hHX
  let l := Real.log (X:ℝ)
  have hl : 0 < l := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  let tail := fun n : ℕ => 162*l^4/l^p*(((ArithmeticFunction.zeta^((r+r)+1)) n:ℕ):ℝ)
  have hw (n : ℕ) : 0 ≤ tail n := by dsimp only [tail]; positivity
  obtain ⟨E,hE,hgood⟩ := RationalArcs.start_budget_of_mass tail hw (by omega) hH hHX hmass
  refine ⟨E,hE,?_⟩
  intro x hx hnot t ht U j b S both
  have hcard : (blockIndices j.val).attach.card ≤ 2*k := by simpa only [card_attach,blockIndices,card_range] using Nat.mul_le_mul_left 2 j.isLt
  have hsub : S ⊆ (blockIndices j.val).attach := fun _ _ => mem_attach ..
  dsimp only
  rw [split_box U b S]
  apply le_trans _ (hgood x hx hnot)
  calc _ ≤ ∑ n∈Ioc x (x+t),tail n := sum_le_sum (fun n hn =>
           clip_group_point hX (by have := (mem_Ioc.mp hn).2; have := (mem_Ico.mp hx).2; omega) U b S ((blockIndices j.val).attach \ S)
             ((card_le_card hsub).trans hcard) ((card_le_card sdiff_subset).trans hcard) (pow_pos hl p) both)
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl (Nat.add_le_add_left ht _)) (fun n _ _ => hw n)

private theorem common_choice {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (I : Finset ι) (K : Finset κ) (hI : I.Nonempty)
    (P : ι→κ→Prop) (h : ∀ i∈I,∃ j∈K,P i j) : ∃ j∈K, ∃ F ⊆ I,I.card ≤ K.card*F.card ∧ ∀ i∈F,P i j := by
  choose key hk hv using (fun i : ↥I => h i i.property)
  have hne : I.attach.Nonempty := by obtain ⟨i,hi⟩ := hI; exact ⟨⟨i,hi⟩,mem_attach ..⟩
  obtain ⟨j,hj,hcount⟩ := MinorArcs.Spectrum.popular_key I.attach hne key K (fun i _ => hk i)
  let D := I.attach.filter (fun i => key i=j)
  let F := D.image Subtype.val
  have hF : F.card=D.card := card_image_of_injective _ Subtype.val_injective
  obtain ⟨i,_,he⟩ := mem_image.mp hj
  refine ⟨j,he ▸ hk i,F,?_,?_,?_⟩
  · intro x hx; obtain ⟨a,_,rfl⟩ := mem_image.mp hx; exact a.property
  · rw [hF]; simpa only [card_attach] using hcount
  · intro x hx; obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; exact (mem_filter.mp ha).2 ▸ hv a

private theorem separated_subfamily (I : Finset ℕ) (hI : I.Nonempty) {H : ℕ} (hH : 0 < H) :
    ∃ F ⊆ I, MinorArcs.Spectrum.Separated H F ∧ I.card ≤ H*F.card := by
  let key := fun x : ℕ => x % H
  obtain ⟨j,_,hc⟩ := MinorArcs.Spectrum.popular_key I hI key (range H) (fun x _ => mem_range.mpr (Nat.mod_lt x hH))
  let F := I.filter (fun x => key x=j)
  refine ⟨F,filter_subset ..,?_,by simpa only [card_range] using hc⟩
  intro x hx y hy hxy
  have he : x % H=y % H := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have hx' := Nat.mod_add_div x H
  have hy' := Nat.mod_add_div y H
  have hdiv : x/H < y/H := lt_of_not_ge (fun h => by have hmul := Nat.mul_le_mul_left H h; omega)
  have hmul := Nat.mul_le_mul_left H (Nat.succ_le_of_lt hdiv)
  rw [Nat.mul_succ] at hmul
  omega

private theorem dyadic_log_count {X : ℕ} (hl : 4 ≤ Real.log X) : ((Nat.log 2 X+1:ℕ):ℝ) ≤ (Real.log X)^2 := by
  have h2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx : 0 ≤ Real.log (X:ℝ) := Real.log_natCast_nonneg _
  have hn : (Nat.log 2 X:ℝ) ≤ 2*Real.log X := by
    rw [←Real.natFloor_logb_natCast]
    exact (Nat.floor_le (div_nonneg hx (by linarith : 0 ≤ Real.log 2))).trans ((div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
      (by linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*Real.log X)]))
  push_cast; nlinarith only [hn,hl,sq_nonneg (Real.log (X:ℝ)-2)]

/-- An actual Heath--Brown box with a power-sized intermediate group cannot explain a dense separated family. -/
theorem intermediate_box_exclusion (A b k : ℕ) : ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ,
    (X:ℝ)^(17/36:ℝ) ≤ H → H ≤ X → RootScale b X H → ∃ bad : Finset ℕ, (bad.card:ℝ) ≤ X/(Real.log X)^A ∧
    ∀ E ⊆ Ico X (2*X), Disjoint E bad → MinorArcs.Spectrum.Separated (4*H) E → ((X:ℝ)/H)/(Real.log X)^A ≤ E.card →
    ∀ z : ℕ→ℂ, (∀ x,‖z x‖=1) → (∀ x∈E, ∃ t ≤ H, (H:ℝ)/(Real.log X)^A ≤
      ‖∑ n∈Ioc x (x+t),((ArithmeticFunction.vonMangoldt n-cramerWeight X n:ℝ):ℂ)*(z x)^n‖) →
    ∀ t : ℕ→ℕ, (∀ x∈E,t x ≤ H) → ∀ (U : ℕ) (j : Fin k) (d : Choice j.val) (S : Finset (↥(blockIndices j.val))),
    (∀ n : ℕ,groupFactor U d S n≠0 → (X:ℝ)^(1/100:ℝ) ≤ n ∧ (n:ℝ) ≤ (X:ℝ)^(31/72:ℝ)) →
    (∀ x∈E,(H:ℝ)/(Real.log X)^A ≤ ‖∑ n∈Ioc x (x+t x),(boxProduct U j.val d n:ℂ)*(z x)^n‖) → False := by
  let A' := A+3
  obtain ⟨p,hp⟩ := group_truncation (A+1) k
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hp,dyadic_exclusion A' p b,((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/200)).comp hn).eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 4,Filter.eventually_ge_atTop (2:ℕ)]
    with X htr hexcl hpow hl hX
  intro H hlo hHX hr
  let l := Real.log (X:ℝ)
  change 4 ≤ l at hl
  have hl1 : 1 ≤ l := by linarith
  have hlp : 0 < l := by linarith
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hxp : 0 < (X:ℝ) := by linarith
  have hh := (Real.rpow_pos_of_pos hxp _).trans_le hlo
  have hH : 0 < H := by exact_mod_cast hh
  obtain ⟨bad,hbad,hTr⟩ := htr H hH hHX
  refine ⟨bad,hbad.trans (div_le_div_of_nonneg_left hxp.le (pow_pos hlp _) (pow_le_pow_right₀ hl1 (Nat.le_succ A))),?_⟩
  intro E hE hdis hs hEc z hz hfull t ht U j d S hsupport hhit
  let α := MinorArcs.clipCoefficient (groupFactor U d S) (l^p)
  let β := MinorArcs.clipCoefficient (groupFactor U d ((blockIndices j.val).attach \ S)) (l^p)
  have hc (n : ℕ) (hn : α n≠0) := hsupport n (by
    intro he; apply hn; change (if |groupFactor U d S n| ≤ l^p then groupFactor U d S n else 0)=0
    rw [he]; split <;> rfl)
  have hα (n : ℕ) (hn : X < n) : α n=0 := by
    by_contra he
    have h := (hc n he).2.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (31/72:ℝ) ≤ 1))
    exact (not_le_of_gt hn) (by exact_mod_cast h)
  have hcoef (f : ArithmeticFunction ℝ) (n : ℕ) : ‖(MinorArcs.clipCoefficient f (l^p) n:ℂ)‖ ≤ l^p := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    change |if |f n| ≤ l^p then f n else 0| ≤ l^p
    split
    · rename_i h; exact h
    · simpa only [abs_zero] using pow_nonneg hlp.le p
  have hcomp (x : ℕ) (hx : x∈E) : ((H:ℝ)/l^A)/2 ≤ ‖MinorArcs.intervalSum (α*β) x (t x) (z x)‖ := by
    let I := Ioc x (x+t x)
    let bsum := ∑ n∈I,(boxProduct U j.val d n:ℂ)*(z x)^n
    let gsum := MinorArcs.intervalSum (α*β) x (t x) (z x)
    have hdiff : ‖bsum-gsum‖ ≤ (H:ℝ)/l^(A+1) := by
      have he : bsum-gsum=∑ n∈I,((boxProduct U j.val d n-(α*β) n:ℝ):ℂ)*(z x)^n := by simp only [bsum,gsum,MinorArcs.intervalSum,I,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
      rw [he]
      apply (norm_sum_le ..).trans
      simp only [norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact hTr x (hE hx) (fun hb => (disjoint_left.mp hdis) hx hb) (t x) (ht x hx) U j d S true
    have hb : (H:ℝ)/l^A ≤ ‖bsum‖ := hhit x hx
    have herr : (H:ℝ)/l^(A+1) ≤ ((H:ℝ)/l^A)/2 := by
      rw [pow_succ,←div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    exact (by linarith only [hb,norm_le_norm_sub_add bsum gsum,hdiff,herr] : ((H:ℝ)/l^A)/2 ≤ ‖gsum‖)
  let J := range (Nat.log 2 X+1)
  let P := fun x u : ℕ => (X:ℝ)^(1/100:ℝ) ≤ 2*((2^u:ℕ):ℝ) ∧ ((2^u:ℕ):ℝ) ≤ (X:ℝ)^(31/72:ℝ) ∧
    ((H:ℝ)/l^A)/2 ≤ (Nat.log 2 X+1:ℕ)*‖MinorArcs.Spectrum.dyadicConvolution (fun n => (α n:ℂ)) (fun n => (β n:ℂ)) (2^u) x (t x) (z x)‖
  have hne : E.Nonempty := card_pos.mp (by exact_mod_cast (div_pos (div_pos hxp hh) (pow_pos hlp A)).trans_le hEc)
  obtain ⟨u,_,F,hFE,hcount,hrow⟩ := common_choice E J hne P (fun x hx => by
    obtain ⟨u,hu,hr⟩ := MinorArcs.Spectrum.dyadic_witness α β hα (by positivity : 0 < ((H:ℝ)/l^A)/2) hc (hcomp x hx)
    exact ⟨u,mem_range.mpr (Nat.lt_succ_of_le hu),hr⟩)
  let M := 2^u
  have hJ : (J.card:ℝ) ≤ l^2 := by simpa only [J,card_range] using dyadic_log_count hl
  have hFnum : ((X:ℝ)/H)/l^A' ≤ F.card := by
    have hC : (E.card:ℝ) ≤ (J.card:ℝ)*F.card := by exact_mod_cast hcount
    apply (div_le_iff₀ (pow_pos hlp _)).mpr
    have hbase := (div_le_iff₀ (pow_pos hlp _)).mp hEc
    have htot := mul_le_mul_of_nonneg_right (hC.trans (mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg F.card))) (pow_nonneg hlp.le A)
    apply hbase.trans (htot.trans _)
    have hi := pow_le_pow_right₀ hl1 (by dsimp only [A']; omega : A+2 ≤ A')
    rw [pow_add l A 2] at hi
    linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg F.card)]
  have hFn : F.Nonempty := card_pos.mp (by exact_mod_cast (div_pos (div_pos hxp hh) (pow_pos hlp _)).trans_le hFnum)
  obtain ⟨x,hx⟩ := hFn
  obtain ⟨hloM,hhiM,_⟩ := hrow x hx
  have hMlo : (X:ℝ)^(1/200:ℝ) ≤ M := by
    have he : (X:ℝ)^(1/200:ℝ)*(X:ℝ)^(1/200:ℝ)=(X:ℝ)^(1/100:ℝ) := by rw [←Real.rpow_add hxp]; norm_num
    change 2 ≤ (X:ℝ)^(1/200:ℝ) at hpow
    linarith only [hloM,he,mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hxp.le (1/200:ℝ))]
  have hMhi := hhiM.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (31/72:ℝ) ≤ 4/9))
  have hshrink : (H:ℝ)/l^A' ≤ H/l^A := div_le_div_of_nonneg_left hh.le (pow_pos hlp _) (pow_le_pow_right₀ hl1 (by dsimp only [A']; omega))
  apply hexcl H M hlo hHX hr hMlo hMhi F (hFE.trans hE) (fun x hx y hy => hs x (hFE hx) y (hFE hy)) hFnum z hz
    (fun x hx => by obtain ⟨r,hr,hh⟩ := hfull x (hFE hx); exact ⟨r,hr,hshrink.trans hh⟩) t (fun x hx => ht x (hFE hx))
    (fun n => (α n:ℂ)) (fun n => (β n:ℂ)) (fun a _ => hcoef _ a) (hcoef _)
  intro y hy
  let V := ‖MinorArcs.Spectrum.dyadicConvolution (fun n => (α n:ℂ)) (fun n => (β n:ℂ)) M y (t y) (z y)‖
  have hv : 0 ≤ V := norm_nonneg _
  have ht := (hrow y hy).2.2
  change ((H:ℝ)/l^A)/2 ≤ (Nat.log 2 X+1:ℕ)*V at ht
  have h := ht.trans (mul_le_mul_of_nonneg_right (dyadic_log_count hl) hv)
  apply (div_le_iff₀ (pow_pos hlp _)).mpr
  have he := (div_le_iff₀ (pow_pos hlp A)).mp (show (H:ℝ)/l^A ≤ 2*(l^2*V) by linarith only [h])
  dsimp only [A']; rw [pow_add l A 3]
  linarith only [he,mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ l by linarith) (mul_nonneg (mul_nonneg (sq_nonneg l) hv) (pow_nonneg hlp.le A))]

/-- The remaining dyadic regime consists of two long smooth slots with a very short complementary coefficient. -/
def TwoSmoothMinor : Prop :=
  ∀ A b : ℕ, ∃ s j : ℕ, ∀ᶠ X : ℕ in Filter.atTop, ∀ H : ℕ, (X:ℝ)^(17/36:ℝ) ≤ H → H ≤ X → RootScale b X H →
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ X/(Real.log X)^A ∧ ∀ x∈Ico X (2*X),x∉E → ∀ t ≤ H,
      ∀ z : ℂ, ‖z‖=1 → ¬MinorArcs.nearRational X H s j z → ∀ d∈family X 200,
      ∀ F : Finset (↥(blockIndices d.1.val)), F.card=2 →
      (∀ i∈F,isSharp d.1.val i.val=false ∧ (X:ℝ)^(5/12:ℝ) < scale (d.2 i.val i.property)) →
      (∀ n : ℕ,groupFactor (rangeCutoff ((3*X:ℕ):ℝ) 200) d.2 ((blockIndices d.1.val).attach \ F) n≠0 → (n:ℝ) ≤ (X:ℝ)^(1/40:ℝ)) →
      ‖boxSum X x t d (fun n => z^n)‖ ≤ H/(Real.log X)^A

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Removing the two-long-smooth regime suffices for uniform additive cancellation at the balanced scale. -/
theorem root_linear_of_two_smooth (hsmooth : TwoSmoothMinor) : RootLinearDiscorrelation := by
  intro b A
  let k := 200
  let c := 2*k+2
  let K := A+c+4
  obtain ⟨s,j,htwo⟩ := hsmooth (K+1) b
  obtain ⟨s₁,hone⟩ := single_long_boxes (K+1) k
  let S := max s (max s₁ (A+7))
  let J := max j (max (s₁+1) (A+8))
  obtain ⟨C,hC,U₀,hmaj⟩ := RationalArcs.major_arcs A J S
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := Real.tendsto_log_atTop.comp hn
  obtain ⟨X₀,hall⟩ := Filter.eventually_atTop.mp (htwo.and <| hone.and <| (intermediate_box_exclusion K b k).and <|
    (box_regimes k (by decide)).and <| (family_log_count k (by decide)).and <| (MinorArcs.cramer_deep_minor (A+1)).and <|
    (hlog.eventually_ge_atTop 8).and (hn.eventually (ThinBoundary.eventual_log_power A 1 1 (by norm_num))))
  refine ⟨C+5,by linarith,max U₀ X₀,?_⟩
  intro X H hX h2 hlo hup hr
  obtain ⟨htwo,hone,hinter,hreg,hfam,hmodel,hlog,hcap⟩ := hall X (le_of_max_le_right hX)
  let l := Real.log (X:ℝ)
  change 8 ≤ l at hlog
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx : 0 < (X:ℝ) := by linarith
  have hhr := (Real.rpow_pos_of_pos hx _).trans_le hlo
  have hH : 0 < H := by exact_mod_cast hhr
  have hHX : H ≤ X := by
    have he : (X:ℝ)^(3/4:ℝ) ≤ X := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3/4:ℝ) ≤ 1)
    exact_mod_cast hup.trans he
  have hlo' := (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/3:ℝ) ≤ 17/36)).trans hlo
  obtain ⟨B₀,hB₀,hmajor⟩ := hmaj X H (le_of_max_le_left hX) h2 hlo hup
  obtain ⟨B₁,hB₁,hOne⟩ := hone H hlo' hHX
  obtain ⟨B₂,hB₂,hTwo⟩ := htwo H hlo hHX hr
  obtain ⟨B₃,hB₃,hInter⟩ := hinter H hlo hHX hr
  let I := Ico X (2*X)
  let B := B₀ ∪ B₁ ∪ B₂ ∪ B₃
  let bad := (I \ B).filter (fun x => ∃ t ≤ H, ∃ z : ℂ, ‖z‖=1 ∧ H/l^A < ‖twistedError X x t z‖)
  have hg (x : ℕ) (h : x∈bad) : x∈I ∧ x∉B₀ ∧ x∉B₁ ∧ x∉B₂ ∧ x∉B₃ := by
    obtain ⟨hI,hB⟩ := mem_sdiff.mp (mem_filter.mp h).1
    simp only [B,mem_union] at hB
    exact ⟨hI,fun h => hB (.inl (.inl (.inl h))),fun h => hB (.inl (.inl (.inr h))),fun h => hB (.inl (.inr h)),fun h => hB (.inr h)⟩
  have hW : ((family X k).card:ℝ)*(2:ℝ)^k ≤ l^c := hfam
  have hcount : (bad.card:ℝ) ≤ X/l^A := by
    by_contra! hmanyBad
    have hne : bad.Nonempty := card_pos.mp (by exact_mod_cast (div_pos hx (pow_pos hlp A)).trans hmanyBad)
    obtain ⟨E,hEb,hsep,hraw⟩ := separated_subfamily bad hne (show 0 < 4*H by omega)
    have hEc : 0 < E.card := by
      by_contra! hzero
      have he : E.card=0 := by omega
      rw [he,Nat.mul_zero] at hraw
      exact (not_le_of_gt (card_pos.mpr hne)) hraw
    have hEn : E.Nonempty := card_pos.mp hEc
    have choice (x : ℕ) : ∃ t : ℕ, ∃ z : ℂ, ‖z‖=1 ∧ (x∈E → t ≤ H ∧ H/l^A < ‖twistedError X x t z‖) := by
      by_cases he : x∈E
      · obtain ⟨t,ht,z,hz,hh⟩ := (mem_filter.mp (hEb he)).2
        exact ⟨t,z,hz,fun _ => ⟨ht,hh⟩⟩
      · exact ⟨0,1,norm_one,fun h => (he h).elim⟩
    choose t z hz hv using choice
    have hfar (x : ℕ) (hx : x∈E) : ¬MinorArcs.nearRational X H S J (z x) := by
      intro h
      obtain ⟨hi,hm,_⟩ := hg x (hEb hx)
      exact (not_lt_of_ge (hmajor x hi hm (t x) (hv x hx).1 (z x) (hz x) (MinorArcs.near_iff_major.mp h))) (hv x hx).2
    have hΛ (x : ℕ) (hx : x∈E) : ((H:ℝ)/l^A)/2 ≤ ‖∑ n∈Ioc x (x+t x),(ArithmeticFunction.vonMangoldt n:ℂ)*(z x)^n‖ := by
      have hm := hmodel H hlo' hHX x (t x) (hv x hx).1 (z x) (hz x)
        (fun hn => hfar x hx (MinorArcs.near_mono hl1 (le_trans (le_max_right ..) (le_max_right ..)) (le_trans (le_max_right ..) (le_max_right ..)) hn))
      have hsum := norm_sub_le (∑ n∈Ioc x (x+t x),(ArithmeticFunction.vonMangoldt n:ℂ)*(z x)^n)
        (∑ n∈Ioc x (x+t x),(cramerWeight X n:ℂ)*(z x)^n)
      have he := (hv x hx).2
      simp only [twistedError,Complex.ofReal_sub,sub_mul,sum_sub_distrib] at he
      have herr : (H:ℝ)/l^(A+1) ≤ ((H:ℝ)/l^A)/2 := by
        rw [pow_succ,←div_div]; exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      change _ ≤ (H:ℝ)/l^(A+1) at hm
      linarith only [he,hsum,hm,herr]
    let P := fun x (d : BoxSlot k) => ((H:ℝ)/l^A)/2 ≤ l^c*‖boxSum X x (t x) d (fun n => (z x)^n)‖
    obtain ⟨d,hd,F,hFE,hFc,hrow⟩ := common_choice E (family X k) hEn P (fun x hx => by
      obtain ⟨d,hd,hc⟩ := box_witness (k:=k) (by decide) (mem_Ico.mp (hg x (hEb hx)).1).1
        (by have := (mem_Ico.mp (hg x (hEb hx)).1).2; have := (hv x hx).1; omega)
        (fun n => (z x)^n) (by positivity : 0 < ((H:ℝ)/l^A)/2) (hΛ x hx)
      exact ⟨d,hd,hc.trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))⟩)
    have hFnum : ((X:ℝ)/H)/l^K ≤ F.card := by
      have hEcast : (bad.card:ℝ) ≤ 4*(H:ℝ)*E.card := by exact_mod_cast hraw
      have hFcast : (E.card:ℝ) ≤ ((family X k).card:ℝ)*F.card := by exact_mod_cast hFc
      have hFam : ((family X k).card:ℝ) ≤ l^c := (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hW
      have hX' := (div_le_iff₀ (pow_pos hlp A)).mp hmanyBad.le
      have hbound := mul_le_mul_of_nonneg_right (hEcast.trans (mul_le_mul_of_nonneg_left (hFcast.trans (mul_le_mul_of_nonneg_right hFam (Nat.cast_nonneg _))) (by positivity))) (pow_nonneg hlp.le A)
      apply (div_le_iff₀ (pow_pos hlp K)).mpr
      apply (div_le_iff₀ hhr).mpr
      have h4 : 4*l^c*l^A ≤ l^K := calc
        _ ≤ l*l^c*l^A := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlp.le c)) (pow_nonneg hlp.le A)
        _ = l^(A+c+1) := by rw [pow_succ,pow_add]; ring
        _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega)
      linarith only [hX',hbound,mul_le_mul_of_nonneg_right h4 (mul_nonneg hhr.le (Nat.cast_nonneg F.card))]
    have hFi : F ⊆ I := fun x hx => (hg x (hEb (hFE hx))).1
    have hFne : F.Nonempty := card_pos.mp (by exact_mod_cast (div_pos (div_pos hx hhr) (pow_pos hlp _)).trans_le hFnum)
    have hBvalue (x : ℕ) (hx : x∈F) : (H:ℝ)/l^K ≤ ‖boxSum X x (t x) d (fun n => (z x)^n)‖ := by
      have h := hrow x hx
      let W := ‖boxSum X x (t x) d (fun n => (z x)^n)‖
      change ((H:ℝ)/l^A)/2 ≤ l^c*W at h
      have hh := (div_le_iff₀ (pow_pos hlp A)).mp (show (H:ℝ)/l^A ≤ 2*(l^c*W) by linarith only [h])
      apply (div_le_iff₀ (pow_pos hlp K)).mpr
      have hc : 2*l^c*l^A ≤ l^K := calc
        _ ≤ l*l^c*l^A := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlp.le c)) (pow_nonneg hlp.le A)
        _ = l^(A+c+1) := by rw [pow_succ,pow_add]; ring
        _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega)
      change (H:ℝ) ≤ W*l^K
      linarith only [hh,mul_le_mul_of_nonneg_left hc (norm_nonneg (boxSum X x (t x) d (fun n => (z x)^n)))]
    have hFfull (x : ℕ) (hx : x∈F) := (hv x (hFE hx)).2.le
    have hshrink : (H:ℝ)/l^K ≤ H/l^A := div_le_div_of_nonneg_left hhr.le (pow_pos hlp _) (pow_le_pow_right₀ hl1 (by dsimp only [K]; omega))
    have hstrict : (H:ℝ)/l^(K+1) < H/l^K := by
      rw [pow_succ l K,←div_div]; exact div_lt_self (div_pos hhr (pow_pos hlp K)) (by linarith only [hlog])
    let U := rangeCutoff ((3*X:ℕ):ℝ) k
    rcases hreg d.1 d.2 (mem_sigma.mp hd).2 with ⟨G,_,_,_,hgroup⟩ | ⟨G,_,hG1,hG2,hslots,_,hrest⟩
    · exact hInter F hFi (disjoint_left.mpr (fun x hx => (hg x (hEb (hFE hx))).2.2.2.2)) (fun x hx y hy => hsep x (hFE hx) y (hFE hy))
        hFnum z hz (fun x hx => ⟨t x,(hv x (hFE hx)).1,hshrink.trans (hFfull x hx)⟩) t (fun x hx => (hv x (hFE hx)).1)
        U d.1 d.2 G hgroup hBvalue
    · obtain ⟨x,hx⟩ := hFne
      have hxE := hFE hx
      have hxB := hg x (hEb hxE)
      by_cases h1 : G.card=1
      · obtain ⟨i,rfl⟩ := card_eq_one.mp h1
        have hi := (hslots i (mem_singleton_self _)).1
        have hi' : i.val < d.1.val+1 := by simpa [isSharp] using hi
        have hrow := hOne x hxB.1 hxB.2.2.1 (t x) (hv x hxE).1 (z x) (hz x)
          (fun hn => hfar x hxE (MinorArcs.near_mono hl1 (le_trans (le_max_left ..) (le_max_right ..)) (le_trans (le_max_left ..) (le_max_right ..)) hn))
          U d.1 d.2 i hi' (by simpa only [sdiff_singleton_eq_erase] using hrest)
        change ‖boxSum X x (t x) d (fun n => (z x)^n)‖ ≤ (H:ℝ)/l^(K+1) at hrow
        exact (not_le_of_gt hstrict) ((hBvalue x hx).trans hrow)
      · have h2' : G.card=2 := by omega
        have hrow := hTwo x hxB.1 hxB.2.2.2.1 (t x) (hv x hxE).1 (z x) (hz x)
          (fun hn => hfar x hxE (MinorArcs.near_mono hl1 (le_max_left ..) (le_max_left ..) hn)) d hd G h2' hslots hrest
        change ‖boxSum X x (t x) d (fun n => (z x)^n)‖ ≤ (H:ℝ)/l^(K+1) at hrow
        exact (not_le_of_gt hstrict) ((hBvalue x hx).trans hrow)
  let exc := insert (2*X) (B ∪ bad)
  refine ⟨exc,?_,?_⟩
  · have he : (exc.card:ℝ) ≤ (B₀.card:ℝ)+B₁.card+B₂.card+B₃.card+bad.card+1 := by
      have hins : exc.card ≤ (B ∪ bad).card+1 := card_insert_le (2*X) (B ∪ bad)
      apply le_trans (by exact_mod_cast hins : (exc.card:ℝ) ≤ ((B ∪ bad).card:ℝ)+1)
      have h := (card_union_le B bad).trans (Nat.add_le_add_right ((card_union_le (B₀ ∪ B₁ ∪ B₂) B₃).trans
        (Nat.add_le_add_right ((card_union_le (B₀ ∪ B₁) B₂).trans (Nat.add_le_add_right (card_union_le B₀ B₁) _)) _)) _)
      exact_mod_cast Nat.add_le_add_right h 1
    have hpK := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega : A ≤ K)
    have hpK' := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega : A ≤ K+1)
    have h1 : 1 ≤ (X:ℝ)/l^A := (one_le_div (pow_pos hlp _)).mpr (by simpa only [one_mul,Real.rpow_one] using hcap)
    have hh := div_le_div_of_nonneg_left hx.le (pow_pos hlp A) hpK
    have hh' := div_le_div_of_nonneg_left hx.le (pow_pos hlp A) hpK'
    change (B₀.card:ℝ) ≤ C*X/l^A at hB₀
    change (B₁.card:ℝ) ≤ X/l^(K+1) at hB₁
    change (B₂.card:ℝ) ≤ X/l^(K+1) at hB₂
    change (B₃.card:ℝ) ≤ X/l^K at hB₃
    change _ ≤ (C+5)*X/l^A
    linarith only [he,hB₀,hB₁.trans hh',hB₂.trans hh',hB₃.trans hh,hcount,h1,show (C+5)*(X:ℝ)/l^A=C*X/l^A+5*(X/l^A) by ring]
  · intro x hx hnot t ht z hz
    have hend : x≠2*X := fun h => hnot (mem_insert.mpr (Or.inl h))
    have hi : x∈I := mem_Ico.mpr ⟨(mem_Icc.mp hx).1,lt_of_le_of_ne (mem_Icc.mp hx).2 hend⟩
    have hB : x∉B := fun h => hnot (mem_insert_of_mem (mem_union_left _ h))
    have hsmall : ‖twistedError X x t z‖ ≤ (H:ℝ)/l^A := le_of_not_gt (fun he =>
      hnot (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,hB⟩,t,ht,z,hz,he⟩))))
    simpa only [twistedError,model_eq_cramer,l] using hsmall

end ShortPrimeWindows

namespace HyperbolaCover

open Finset

private def strip (m q a B N : ℕ) := (Icc 1 N).filter (fun n => q*n ≤ a*m+B ∧ a*m ≤ q*n+B)

private theorem strip_count (m q a B N : ℕ) (hq : 0 < q) : (strip m q a B N).card ≤2*B/q+1 := by
  let S := strip m q a B N
  change S.card ≤ 2*B/q+1
  by_cases hne : S.Nonempty
  · let s := S.min' hne
    have hs := (mem_filter.mp (S.min'_mem hne)).2
    change q*s ≤ a*m+B ∧ a*m ≤ q*s+B at hs
    have hsub : S ⊆ Icc s (s+2*B/q) := by
      intro n hn
      have hsn := S.min'_le n hn
      obtain ⟨_,hn₁,_⟩ := mem_filter.mp hn
      have he : q*(n-s) ≤2*B := by
        rw [Nat.mul_sub]; change q*n ≤ a*m+B at hn₁; omega
      have hd : n-s ≤2*B/q := (Nat.le_div_iff_mul_le hq).mpr (by rwa [Nat.mul_comm _ q])
      exact mem_Icc.mpr ⟨hsn,by omega⟩
    simpa only [Nat.card_Icc,Nat.add_assoc,Nat.add_sub_cancel_left] using card_le_card hsub
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty]; exact Nat.zero_le _

private noncomputable def closeAt (m q Q N : ℕ) := (Icc 1 N).filter (fun n => ∃ a : ℕ, q*n ≤ a*m+m/Q ∧ a*m ≤ q*n+m/Q)

private theorem fixed_direction_count {M m q Q N : ℕ} (hM : 0 < M) (hm : m∈Ico M (2*M)) (hq : 0 < q) (hQ : 0 < Q) :
    ((closeAt m q Q N).card:ℝ) ≤ ((q:ℝ)*N/M+2)*(4*M/(Q*(q:ℝ))+1) := by
  let B := m/Q
  let A := (q*N+B)/m
  let S := closeAt m q Q N
  have hmpos : 0 < m := hM.trans_le (mem_Ico.mp hm).1
  have hr : 0 <(M:ℝ) := by exact_mod_cast hM
  have hmr : 0 <(m:ℝ) := by exact_mod_cast hmpos
  have hqr : 0 <(q:ℝ) := by exact_mod_cast hq
  have hQr : 0 <(Q:ℝ) := by exact_mod_cast hQ
  have hsub : S ⊆ (range (A+1)).biUnion (fun a => strip m q a B N) := by
    intro n hn
    obtain ⟨hnI,a,h₁,h₂⟩ := mem_filter.mp hn
    have ha : a ≤ A := (Nat.le_div_iff_mul_le hmpos).mpr (h₂.trans (Nat.add_le_add_right (Nat.mul_le_mul_left q (mem_Icc.mp hnI).2) B))
    exact mem_biUnion.mpr ⟨a,mem_range.mpr (Nat.lt_succ_of_le ha),mem_filter.mpr ⟨hnI,h₁,h₂⟩⟩
  have hcount : S.card ≤(A+1)*(2*B/q+1) := calc
    _ ≤ ∑ a∈range (A+1),(strip m q a B N).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _a∈range (A+1),(2*B/q+1) := sum_le_sum (fun a _ => strip_count m q a B N hq)
    _ = _ := by simp
  have hB : (B:ℝ) ≤(m:ℝ)/Q := Nat.cast_div_le
  have hB1 : (B:ℝ) ≤ m := Nat.cast_le.mpr (Nat.div_le_self m Q)
  have hAr : (A:ℝ) ≤ (q:ℝ)*N/M+1 := calc
    _ ≤ (((q*N+B:ℕ):ℝ)/(m:ℝ)) := Nat.cast_div_le
    _ ≤ ((q:ℝ)*N+m)/m := by push_cast; gcongr
    _ = (q:ℝ)*N/m+1 := by rw [add_div,div_self hmr.ne']
    _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_left (by positivity) hr (Nat.cast_le.mpr (mem_Ico.mp hm).1)) _
  have hBr : ((2*B/q:ℕ):ℝ) ≤4*M/(Q*(q:ℝ)) := calc
    _ ≤ ((2*B:ℕ):ℝ)/q := Nat.cast_div_le
    _ ≤ (2*((2*(M:ℝ))/Q))/q := by push_cast; gcongr; exact hB.trans (div_le_div_of_nonneg_right (by exact_mod_cast (mem_Ico.mp hm).2.le) hQr.le)
    _ = _ := by ring
  apply (Nat.cast_le.mpr hcount).trans
  push_cast
  exact mul_le_mul (by linarith only [hAr]) (by linarith only [hBr]) (by positivity) (by positivity)

/-- Lattice points whose slope is approximated with a short denominator, counted before a window is chosen. -/
noncomputable def smallDirectionPairs (M N D Q : ℕ) := (Ico M (2*M) ×ˢ Icc 1 N).filter (fun p => ∃ q∈Ioc 0 D, p.2∈closeAt p.1 q Q N)

theorem small_direction_count {M N D Q : ℕ} (hM : 0 < M) (hQ : 0 < Q) :
    ((smallDirectionPairs M N D Q).card:ℝ) ≤ 4*M*N*D/Q+(N:ℝ)*D^2+8*(M:ℝ)^2*(1+Real.log D)/Q+2*M*D := by
  let I := Ico M (2*M)
  let F := fun m => (Icc 1 N).filter (fun n => ∃ q∈Ioc 0 D,n∈closeAt m q Q N)
  have hrows : (smallDirectionPairs M N D Q).card=∑ m∈I,(F m).card :=
    MinorArcs.Spectrum.incidence_rows I (Icc 1 N) (fun m n => ∃ q∈Ioc 0 D,n∈closeAt m q Q N)
  have hr : 0 <(M:ℝ) := by exact_mod_cast hM
  have hQr : 0 <(Q:ℝ) := by exact_mod_cast hQ
  let bound := fun q : ℕ => 4*(N:ℝ)/Q+(D:ℝ)*N/M+(8*(M:ℝ)/Q)*(q:ℝ)⁻¹+2
  have hrow (m : ℕ) (hm : m∈I) : ((F m).card:ℝ) ≤ ∑ q∈Ioc 0 D,bound q := by
    have hsub : F m ⊆ (Ioc 0 D).biUnion (fun q => closeAt m q Q N) := by
      intro n hn
      have hmem : n∈Icc 1 N ∧ ∃ q∈Ioc 0 D,n∈closeAt m q Q N := by simpa only [F,mem_filter] using hn
      obtain ⟨_,q,hq,hh⟩ := hmem
      exact mem_biUnion.mpr ⟨q,hq,hh⟩
    have hc : (F m).card ≤∑ q∈Ioc 0 D,(closeAt m q Q N).card := (card_le_card hsub).trans card_biUnion_le
    apply (by exact_mod_cast hc : ((F m).card:ℝ) ≤∑ q∈Ioc 0 D,((closeAt m q Q N).card:ℝ)).trans
    apply sum_le_sum
    intro q hq
    have hqp : 0 <(q:ℝ) := by exact_mod_cast (mem_Ioc.mp hq).1
    apply (fixed_direction_count hM hm (mem_Ioc.mp hq).1 hQ).trans
    calc _ = 4*(N:ℝ)/Q+(q:ℝ)*N/M+(8*(M:ℝ)/Q)*(q:ℝ)⁻¹+2 := by field_simp; ring
         _ ≤ _ := by dsimp only [bound]; gcongr; exact_mod_cast (mem_Ioc.mp hq).2
  have hI : I.card=M := by dsimp only [I]; rw [Nat.card_Ico]; omega
  have he : (∑ q∈Ioc 0 D,bound q) = D*(4*(N:ℝ)/Q+D*N/M)+(8*M/Q)*(harmonic D:ℝ)+D*2 := by
    dsimp only [bound]
    rw [Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337.DivisorSquareMean.real_harmonic_eq_sum]
    simp only [sum_add_distrib,←mul_sum,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
    ring
  rw [hrows,Nat.cast_sum]
  apply (sum_le_sum hrow).trans
  rw [sum_const,hI,nsmul_eq_mul,he]
  calc _ ≤ (M:ℝ)*(D*(4*(N:ℝ)/Q+D*N/M)+(8*M/Q)*(1+Real.log D)+D*2) := by
           gcongr; exact harmonic_le_one_add_log D
       _ = _ := by field_simp

/-- Denominators shorter than a logarithmic fraction of the chosen scale contribute negligible total mass. -/
theorem short_direction_saving (A : ℕ) {κ : ℝ} (hκ : 0 <κ) : ∀ᶠ X : ℕ in Filter.atTop,
    ∀ M N Q : ℕ, 0 < M → M ≤ N → N ≤ X → (X:ℝ)^κ ≤ Q → Q^2 ≤ M →
      ((smallDirectionPairs M N ⌊(Q:ℝ)/(Real.log X)^(A+1)⌋₊ Q).card:ℝ) ≤ M*N/(Real.log X)^A := by
  let K := A+1
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hn.eventually (ThinBoundary.eventual_log_power (K+1) κ 16 hκ),
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 8,Filter.eventually_ge_atTop (2:ℕ)] with X hgrow hlog hX
  intro M N Q hM hMN hNX hlarge hQsq
  let l := Real.log (X:ℝ)
  let L := l^K
  let D := ⌊(Q:ℝ)/L⌋₊
  change 8 ≤ l at hlog
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hL : 0 < L := pow_pos hlp _
  have hL1 : 1 ≤ L := one_le_pow₀ hl1
  have hxp : 0 <(X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hqp : 0 <(Q:ℝ) := (Real.rpow_pos_of_pos hxp _).trans_le hlarge
  have hq : 0 < Q := by exact_mod_cast hqp
  have hD : (D:ℝ) ≤(Q:ℝ)/L := Nat.floor_le (by positivity)
  have hDM : D ≤ Q := by exact_mod_cast hD.trans (div_le_self (Nat.cast_nonneg Q) hL1)
  have hQN : Q ≤ N := (show Q ≤ Q^2 by simpa [sq] using Nat.le_mul_self Q).trans (hQsq.trans hMN)
  have hdlog := MinorArcs.log_mono_nat (hDM.trans (hQN.trans hNX))
  have hbudget : 8*(1+Real.log D)*L ≤(Q:ℝ) := calc
    _ ≤ 16*l*L := by linarith only [mul_le_mul_of_nonneg_right hdlog hL.le,mul_le_mul_of_nonneg_right hl1 hL.le]
    _ = 16*l^(K+1) := by rw [pow_succ]; dsimp only [L]; ring
    _ ≤ _ := hgrow.trans hlarge
  have hfirst : 4*(M:ℝ)*N*D/Q ≤ 4*(M:ℝ)*N/L := by
    calc _ ≤ 4*(M:ℝ)*N*(Q/L)/Q := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by positivity)) hqp.le
         _ = _ := by field_simp
  have hdsq : (D:ℝ)^2 ≤(M:ℝ)/L := calc
    _ ≤ ((Q:ℝ)/L)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD 2
    _ = ((Q:ℝ)^2/L)*(1/L) := by ring
    _ ≤ ((M:ℝ)/L)*1 := mul_le_mul (div_le_div_of_nonneg_right (by exact_mod_cast hQsq) hL.le)
      ((div_le_one hL).mpr hL1) (by positivity) (by positivity)
    _ = _ := mul_one _
  have hthird : 8*(M:ℝ)^2*(1+Real.log D)/Q ≤ (M:ℝ)*N/L := by
    calc _ ≤ (M:ℝ)^2/L := (div_le_div_iff₀ hqp hL).mpr (by linarith only [mul_le_mul_of_nonneg_right hbudget (sq_nonneg (M:ℝ))])
         _ ≤ _ := div_le_div_of_nonneg_right (by rw [sq]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hMN) (Nat.cast_nonneg M)) hL.le
  have hDN : (D:ℝ) ≤(N:ℝ)/L := hD.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hQN) hL.le)
  apply (small_direction_count (M:=M) (N:=N) (D:=D) hM hq).trans
  calc _ ≤ 4*(M:ℝ)*N/L+(N:ℝ)*((M:ℝ)/L)+(M:ℝ)*N/L+2*(M:ℝ)*((N:ℝ)/L) := by
            exact add_le_add (add_le_add (add_le_add hfirst (mul_le_mul_of_nonneg_left hdsq (Nat.cast_nonneg N))) hthird)
              (mul_le_mul_of_nonneg_left hDN (by positivity))
       _ = 8*((M:ℝ)*N/L) := by ring
       _ = ((M:ℝ)*N/l^A)*(8/l) := by dsimp only [L,K]; rw [pow_succ]; ring
       _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hlp).mpr hlog)

private theorem point_multiplicity (I : Finset ℕ) (n H : ℕ) : (I.filter (fun x => n∈Ioc x (x+H))).card ≤ H := by
  have hsub : I.filter (fun x => n∈Ioc x (x+H)) ⊆ Ico (n-H) n := by
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hx).2
    exact mem_Ico.mpr ⟨by omega,hl⟩
  exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)

/-- Averaging the short directions over the starting point costs at most the physical length of the window. -/
theorem short_direction_window_mass (A : ℕ) {κ : ℝ} (hκ : 0 <κ) : ∀ᶠ X : ℕ in Filter.atTop,
    ∀ M N Q : ℕ, 0 < M → M ≤ N → N ≤ X → (X:ℝ)^κ ≤ Q → Q^2 ≤ M → ∀ H d : ℕ,
    let P := smallDirectionPairs M N ⌊(Q:ℝ)/(Real.log X)^(A+1)⌋₊ Q
    (∑ x∈Ico X (2*X),((P.filter (fun p => d*p.1*p.2∈Ioc x (x+H))).card:ℝ)) ≤ (H:ℝ)*(M*N/(Real.log X)^A) := by
  filter_upwards [short_direction_saving A hκ] with X hx
  intro M N Q hM hMN hNX hlo hQ H d
  let P := smallDirectionPairs M N ⌊(Q:ℝ)/(Real.log X)^(A+1)⌋₊ Q
  let I := Ico X (2*X)
  have he : (∑ x∈I,(P.filter (fun p => d*p.1*p.2∈Ioc x (x+H))).card) =
      ∑ p∈P,(I.filter (fun x => d*p.1*p.2∈Ioc x (x+H))).card := by
    simp only [card_eq_sum_ones,sum_filter]; rw [sum_comm]
  have hc : (∑ p∈P,(I.filter (fun x => d*p.1*p.2∈Ioc x (x+H))).card) ≤ P.card*H :=
    (sum_le_sum (fun p _ => point_multiplicity I (d*p.1*p.2) H)).trans_eq (by simp)
  apply le_trans (by exact_mod_cast he.le.trans hc : (∑ x∈I,((P.filter (fun p => d*p.1*p.2∈Ioc x (x+H))).card:ℝ)) ≤(P.card:ℝ)*H)
  rw [mul_comm (P.card:ℝ)]
  exact mul_le_mul_of_nonneg_left (hx M N Q hM hMN hNX hlo hQ) (Nat.cast_nonneg H)

/-- A finite interval cover of sampled slopes has a disjoint assignment with order-convex fibers. -/
private theorem ordered_interval_choice {ι : Type*} [DecidableEq ι] (S : Finset ℝ) (D : Finset ι) (l r : ι→ℝ)
    (hcover : ∀ x : ↥S, ∃ i∈D, l i ≤ x.val ∧ x.val ≤ r i) :
    ∃ f : ↥S→ι, (∀ x, f x∈D ∧ l (f x) ≤ x.val ∧ x.val ≤ r (f x)) ∧
      ∀ x y z, x.val ≤ y.val → y.val ≤ z.val → f x=f z → f y=f x := by
  let C := fun x : ↥S => D.filter (fun i => l i ≤ x.val ∧ x.val ≤ r i)
  have nonempty (x : ↥S) : (C x).Nonempty := by
    obtain ⟨i,hi,hh⟩ := hcover x
    exact ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩
  choose top ht hmax using fun x : ↥S => (C x).exists_max_image r (nonempty x)
  let v := fun x : ↥S => r (top x)
  have hmono {x y : ↥S} (hxy : x.val ≤ y.val) : v x ≤ v y := by
    by_cases h : y.val ≤ v x
    · exact hmax y _ (mem_filter.mpr ⟨(mem_filter.mp (ht x)).1,(mem_filter.mp (ht x)).2.1.trans hxy,h⟩)
    · exact (le_of_not_ge h).trans (mem_filter.mp (ht y)).2.2
  let Y := D.image r
  let G := fun b : ↥Y => D.filter (fun i => r i=b.val)
  have hn (b : ↥Y) : (G b).Nonempty := by
    obtain ⟨i,hi,he⟩ := mem_image.mp b.property
    exact ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  choose pick hp hmin using fun b : ↥Y => (G b).exists_min_image l (hn b)
  let value := fun x : ↥S => (⟨v x,mem_image_of_mem r (mem_filter.mp (ht x)).1⟩ : ↥Y)
  let f := fun x => pick (value x)
  have he (x : ↥S) : r (f x)=v x := (mem_filter.mp (hp (value x))).2
  refine ⟨f,?_,?_⟩
  · intro x
    have ht' : top x∈G (value x) := mem_filter.mpr ⟨(mem_filter.mp (ht x)).1,rfl⟩
    exact ⟨(mem_filter.mp (hp (value x))).1,(hmin _ _ ht').trans (mem_filter.mp (ht x)).2.1,
      (mem_filter.mp (ht x)).2.2.trans_eq (he x).symm⟩
  · intro x y z hxy hyz h
    have heq : v x=v z := (he x).symm.trans ((congrArg r h).trans (he z))
    have hmid : v y=v x := le_antisymm ((hmono hyz).trans_eq heq.symm) (hmono hxy)
    exact congrArg pick (Subtype.ext hmid : value y=value x)

/-- Each slope receives one reduced Dirichlet approximant and each approximant occupies an interval in slope order. -/
theorem disjoint_directions (S : Finset ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ f : ↥S→ℚ, (∀ x, (f x).den ≤ Q ∧ |x.val-(f x:ℝ)|≤1/((Q:ℝ)*(f x).den)) ∧
      ∀ x y z, x.val ≤ y.val → y.val ≤ z.val → f x=f z → f y=f x := by
  choose a ha hden using fun x : ↥S => Real.exists_rat_abs_sub_le_and_den_le x.val hQ
  let D := S.attach.image a
  let w := fun r : ℚ => 1/((Q:ℝ)*r.den)
  let lo := fun r : ℚ => (r:ℝ)-w r
  let hi := fun r : ℚ => (r:ℝ)+w r
  have hQr : 0 <(Q:ℝ) := by exact_mod_cast hQ
  have hcov (x : ↥S) : ∃ r∈D, lo r ≤ x.val ∧ x.val ≤ hi r := by
    have hp : 0 <((a x).den:ℝ) := by exact_mod_cast (a x).pos
    have habs := (ha x).trans (one_div_le_one_div_of_le (mul_pos hQr hp)
      (mul_le_mul_of_nonneg_right (by linarith : (Q:ℝ) ≤ Q+1) hp.le))
    have hh := abs_le.mp habs
    exact ⟨a x,mem_image_of_mem _ (mem_attach _ _),by dsimp only [lo,w]; linarith only [hh.1],
      by dsimp only [hi,w]; linarith only [hh.2]⟩
  obtain ⟨f,hf,hordered⟩ := ordered_interval_choice S D lo hi hcov
  refine ⟨f,?_,hordered⟩
  intro x
  obtain ⟨hd,hlo,hhi⟩ := hf x
  obtain ⟨u,_,hu⟩ := mem_image.mp hd
  refine ⟨hu ▸ hden u,abs_le.mpr ⟨?_,?_⟩⟩
  · dsimp only [lo,w] at hlo; linarith only [hlo]
  · dsimp only [hi,w] at hhi; linarith only [hhi]

/-- Passing from a slope interval to its integral tangent direction preserves the exact error bound. -/
theorem direction_error {m n Q : ℕ} (hm : 0 < m) (hn : 0 < n) (hQ : 0 < Q) (r : ℚ)
    (h : |(n:ℝ)/m-(r:ℝ)|≤1/((Q:ℝ)*r.den)) :
    0 ≤ r.num ∧ r.num.natAbs.Coprime r.den ∧ Nat.dist (r.den*n) (r.num.natAbs*m) ≤ m/Q := by
  have hmp : 0 <(m:ℝ) := by exact_mod_cast hm
  have hnp : 0 <(n:ℝ) := by exact_mod_cast hn
  have hqp : 0 <(r.den:ℝ) := by exact_mod_cast r.pos
  have hQr : 1 ≤(Q:ℝ) := by exact_mod_cast hQ
  have hQp : 0 <(Q:ℝ) := by linarith
  rw [Rat.cast_def] at h
  have hprod : |(r.den:ℝ)*n-(r.num:ℝ)*m| ≤ (m:ℝ)/Q := calc
    _ = |(n:ℝ)/m-(r.num:ℝ)/r.den| * ((m:ℝ)*r.den) := by
      rw [←abs_of_pos (mul_pos hmp hqp),←abs_mul]; congr 1; field_simp
    _ ≤ (1/((Q:ℝ)*r.den))*((m:ℝ)*r.den) := mul_le_mul_of_nonneg_right h (mul_nonneg hmp.le hqp.le)
    _ = _ := by field_simp
  have hnz : 0 ≤ r.num := by
    by_contra! hneg
    have hh : (r.num:ℝ) ≤-1 := by exact_mod_cast (show r.num ≤-1 by omega)
    have hmn := (le_abs_self _).trans hprod
    have hdiv := div_le_self hmp.le hQr
    nlinarith [mul_le_mul_of_nonneg_right hh hmp.le,mul_pos hqp hnp]
  have hcast : (r.num.natAbs:ℝ)=(r.num:ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) (Int.natAbs_of_nonneg hnz)
  have he : (Nat.dist (r.den*n) (r.num.natAbs*m):ℝ) = |(r.den:ℝ)*n-(r.num:ℝ)*m| := by
    rcases le_total (r.den*n) (r.num.natAbs*m) with hl | hl
    · rw [Nat.dist_eq_sub_of_le hl,Nat.cast_sub hl,abs_of_nonpos (by
        have hr : (r.den:ℝ)*n ≤ r.num.natAbs*m := by exact_mod_cast hl
        linarith only [hcast ▸ hr])]
      push_cast; rw [hcast]; ring
    · rw [Nat.dist_eq_sub_of_le_right hl,Nat.cast_sub hl,abs_of_nonneg (by
        have hr : (r.num.natAbs:ℝ)*m ≤ r.den*n := by exact_mod_cast hl
        linarith only [hcast ▸ hr])]
      push_cast; rw [hcast]
  refine ⟨hnz,r.reduced,(Nat.le_div_iff_mul_le hQ).mpr ?_⟩
  have hh := (le_div_iff₀ hQp).mp (he.le.trans hprod)
  exact_mod_cast hh

private def intercept (a q : ℕ) (p : ℕ×ℕ) : ℕ := q*p.2+a*p.1

def tangentRegion (X H M a q B : ℕ) : Finset (ℕ×ℕ) :=
  (Ico M (2*M) ×ˢ Icc 1 ((X+H)/M)).filter (fun p => p.1*p.2∈Ioc X (X+H) ∧ Nat.dist (q*p.2) (a*p.1) ≤ B)

private theorem discriminant (a q m n : ℕ) :
    (q*n+a*m)^2=4*a*q*(m*n)+(Nat.dist (q*n) (a*m))^2 := by
  rcases le_total (q*n) (a*m) with h | h
  · rw [Nat.dist_eq_sub_of_le h]; zify [h]; ring
  · rw [Nat.dist_eq_sub_of_le_right h]; zify [h]; ring

/-- All points with the same integral intercept lie on one progression in the primitive tangent direction. -/
theorem same_intercept {a q m n u v : ℕ} (hq : 0 < q) (hcop : a.Coprime q) (hum : u ≤ m)
    (he : q*n+a*m=q*v+a*u) : ∃ t : ℕ, m=u+q*t ∧ v=n+a*t := by
  have hvn : n ≤ v := by
    apply Nat.le_of_mul_le_mul_left _ hq
    have h := Nat.mul_le_mul_left a hum
    omega
  have hdiff : q*(v-n)=a*(m-u) := by rw [Nat.mul_sub,Nat.mul_sub]; omega
  have hd : q ∣ m-u := hcop.symm.dvd_of_dvd_mul_left (show q ∣ a*(m-u) from ⟨v-n,hdiff.symm⟩)
  obtain ⟨t,ht⟩ := hd
  have hm : m=u+q*t := by omega
  have hh : q*(v-n)=q*(a*t) := by rw [hdiff,ht]; ring
  have hv := Nat.mul_left_cancel hq hh
  exact ⟨t,hm,by omega⟩

/-- The discriminant bounds the number of occupied parallel lines of any chosen direction. -/
theorem intercept_count {X H M a q B : ℕ} (hX : 0 < X) (hq : 0 < q) :
    (((tangentRegion X H M a q B).image (intercept a q)).card:ℝ) ≤
      1+(2*(M:ℝ))*(4*(a:ℝ)*q*H+(B:ℝ)^2)/((q:ℝ)*X) := by
  let S := tangentRegion X H M a q B
  let C := S.image (intercept a q)
  let P : ℝ := 4*(a:ℝ)*q*H+(B:ℝ)^2
  let K : ℝ := 2*M*P/((q:ℝ)*X)
  have hxp : 0 <(X:ℝ) := by exact_mod_cast hX
  have hqp : 0 <(q:ℝ) := by exact_mod_cast hq
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hdata (c : ℕ) (hc : c∈C) :
      4*a*q*X ≤ c^2 ∧ c^2 ≤4*a*q*(X+H)+B^2 ∧ q*X ≤2*M*c := by
    obtain ⟨⟨m,n⟩,hp,rfl⟩ := mem_image.mp hc
    obtain ⟨hpair,hwindow,hslope⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hwindow
    have hm := (mem_Ico.mp (mem_product.mp hpair).1).2.le
    change 4*a*q*X ≤(q*n+a*m)^2 ∧ (q*n+a*m)^2 ≤ _ ∧ q*X ≤2*M*(q*n+a*m)
    rw [discriminant]
    refine ⟨(Nat.mul_le_mul_left _ hlo.le).trans (Nat.le_add_right ..),
      Nat.add_le_add (Nat.mul_le_mul_left _ hhi) (Nat.pow_le_pow_left hslope _),?_⟩
    calc q*X ≤ q*(m*n) := Nat.mul_le_mul_left _ hlo.le
         _ = m*(q*n) := by ring
         _ ≤ _ := Nat.mul_le_mul hm (Nat.le_add_right ..)
  change (C.card:ℝ) ≤1+K
  by_cases hne : C.Nonempty
  · let c := C.min' hne
    obtain ⟨hlo,_,hcx⟩ := hdata c (C.min'_mem hne)
    have hlow : 4*(a:ℝ)*q*X ≤(c:ℝ)^2 := by exact_mod_cast hlo
    have hcX : (q:ℝ)*X ≤2*M*c := by exact_mod_cast hcx
    have span : C ⊆ Icc c (c+⌊K⌋₊) := by
      intro u hu
      have hstart : c ≤ u := C.min'_le u hu
      have hbase : (c:ℝ) ≤ u := by exact_mod_cast hstart
      have he : (u:ℝ)^2 ≤4*(a:ℝ)*q*(X+H)+(B:ℝ)^2 := by exact_mod_cast (hdata u hu).2.1
      have hdiff : ((u:ℝ)-c)*c ≤ P := by
        dsimp only [P]
        nlinarith only [he,hlow,mul_nonneg (sub_nonneg.mpr hbase) (Nat.cast_nonneg (α:=ℝ) u)]
      have hh : ((u-c:ℕ):ℝ) ≤ K := by
        rw [Nat.cast_sub hstart]
        apply (le_div_iff₀ (mul_pos hqp hxp)).mpr
        calc _ ≤ ((u:ℝ)-c)*(2*M*c) := mul_le_mul_of_nonneg_left hcX (sub_nonneg.mpr hbase)
             _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤2*(M:ℝ))]
      exact mem_Icc.mpr ⟨hstart,by have hh' := Nat.le_floor hh; omega⟩
    have hc : C.card ≤⌊K⌋₊+1 := by simpa only [Nat.card_Icc,Nat.add_assoc,Nat.add_sub_cancel_left] using card_le_card span
    exact (Nat.cast_le.mpr hc).trans (by rw [Nat.cast_add,Nat.cast_one]; linarith only [Nat.floor_le hK])
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]; linarith

/-- Each occupied line has an explicit consecutive parameter range containing all its points. -/
theorem points_on_line {X H M a q B c : ℕ} (ha : 0 < a) (hq : 0 < q) (hcop : a.Coprime q) :
    let E := (tangentRegion X H M a q B).filter (fun p => intercept a q p=c)
    E.card ≤ B/(a*q)+1 := by
  let E := (tangentRegion X H M a q B).filter (fun p => intercept a q p=c)
  change E.card ≤ _
  by_cases hne : E.Nonempty
  · have hne' := hne.image Prod.fst
    obtain ⟨⟨u,v⟩,hu,heq⟩ := mem_image.mp ((E.image Prod.fst).min'_mem hne')
    have hu₀ := (mem_filter.mp (mem_filter.mp hu).1).2.2
    have hu' : q*v ≤ a*u+B := by
      change Nat.dist (q*v) (a*u) ≤ B at hu₀; rw [Nat.dist] at hu₀; omega
    have cover : E ⊆ (range (B/(a*q)+1)).image (fun t => (u+q*t,v-a*t)) := by
      rintro ⟨m,n⟩ hp
      have hmin : u ≤ m := by
        have h := (E.image Prod.fst).min'_le m (mem_image_of_mem Prod.fst hp)
        change u=(E.image Prod.fst).min' hne' at heq
        rwa [←heq] at h
      obtain ⟨t,hm,hv⟩ := same_intercept hq hcop hmin ((mem_filter.mp hp).2.trans (mem_filter.mp hu).2.symm)
      have hn := (mem_filter.mp (mem_filter.mp hp).1).2.2
      change Nat.dist (q*n) (a*m) ≤ B at hn
      rw [Nat.dist] at hn
      have ha' : a*m ≤ q*n+B := by omega
      have hsum := Nat.add_le_add hu' ha'
      change m=u+q*t at hm
      change v=n+a*t at hv
      rw [hm,hv] at hsum
      have halg : q*(n+a*t)+a*(u+q*t)=q*n+a*u+2*(a*q*t) := by ring
      rw [halg] at hsum
      have hbound : t ≤ B/(a*q) := (Nat.le_div_iff_mul_le (Nat.mul_pos ha hq)).mpr (by
        rw [Nat.mul_comm t (a*q)]; omega)
      exact mem_image.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le hbound),Prod.ext hm.symm (by omega)⟩
    have h := (card_le_card cover).trans card_image_le
    rwa [card_range] at h
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty]; exact Nat.zero_le _

private def ambient (X H M : ℕ) : Finset (ℕ×ℕ) :=
  (Ico M (2*M) ×ˢ Icc 1 ((X+H)/M)).filter (fun p => p.1*p.2∈Ioc X (X+H))

private noncomputable def slope (p : ℕ×ℕ) : ℝ := (p.2:ℝ)/p.1

/-- Assign one primitive direction to every lattice point compatibly with the ordering of all sampled slopes. -/
theorem assigned_directions (X H : ℕ) {M Q : ℕ} (hM : 0 < M) (hQ : 0 < Q) :
    ∃ label : ℕ×ℕ→ℚ,
      (∀ p∈ambient X H M, (label p).den ≤ Q ∧ 0 ≤(label p).num ∧ (label p).num.natAbs.Coprime (label p).den ∧
          Nat.dist ((label p).den*p.2) ((label p).num.natAbs*p.1) ≤ p.1/Q) ∧
      ∀ p∈ambient X H M, ∀ u∈ambient X H M, ∀ r∈ambient X H M,
        slope p ≤ slope u → slope u ≤ slope r → label p=label r → label u=label p := by
  let A := ambient X H M
  let S := A.image slope
  obtain ⟨f,hf,hord⟩ := disjoint_directions S hQ
  let label := fun p : ℕ×ℕ => if h : slope p∈S then f ⟨slope p,h⟩ else 0
  have he (p : ℕ×ℕ) (hp : p∈A) : label p=f ⟨slope p,mem_image_of_mem slope hp⟩ := by
    dsimp only [label]
    split
    · rfl
    · rename_i h; exact (h (mem_image_of_mem slope hp)).elim
  refine ⟨label,?_,?_⟩
  · intro p hp
    rw [he p hp]
    obtain ⟨hd,ha⟩ := hf ⟨slope p,mem_image_of_mem slope hp⟩
    obtain ⟨hm,hn⟩ := mem_product.mp (mem_filter.mp hp).1
    exact ⟨hd,direction_error (hM.trans_le (mem_Ico.mp hm).1) (mem_Icc.mp hn).1 hQ _ ha⟩
  · intro p hp u hu r hr h₁ h₂ heq
    rw [he p hp,he r hr] at heq
    rw [he u hu,he p hp]
    exact hord ⟨_,mem_image_of_mem slope hp⟩ ⟨_,mem_image_of_mem slope hu⟩ ⟨_,mem_image_of_mem slope hr⟩ h₁ h₂ heq

private theorem ordinate_reverse {a q : ℕ} {p r : ℕ×ℕ} (hq : 0 < q) (hm : p.1 ≤ r.1)
    (he : intercept a q p=intercept a q r) : r.2 ≤ p.2 := by
  apply Nat.le_of_mul_le_mul_left _ hq
  dsimp only [intercept] at he
  have h := Nat.mul_le_mul_left a hm
  omega

private theorem product_order_on_line {a q : ℕ} {p r : ℕ×ℕ} (hq : 0 < q) (hm : p.1 ≤ r.1)
    (he : intercept a q p=intercept a q r) :
    (a*r.1 ≤ q*r.2 → p.1*p.2 ≤ r.1*r.2) ∧ (q*p.2 ≤ a*p.1 → r.1*r.2 ≤ p.1*p.2) := by
  have hqz : 0 <(q:ℤ) := by exact_mod_cast hq
  have hmx : 0 ≤(r.1:ℤ)-p.1 := sub_nonneg.mpr (Int.ofNat_le.mpr hm)
  have hid : (q:ℤ)*((r.1:ℤ)*r.2-(p.1:ℤ)*p.2) = ((r.1:ℤ)-p.1)*((q:ℤ)*r.2-(a:ℤ)*p.1) := by
    have h : (q:ℤ)*p.2+(a:ℤ)*p.1=(q:ℤ)*r.2+(a:ℤ)*r.1 := by exact_mod_cast he
    linear_combination -(p.1:ℤ)*h
  constructor
  · intro h
    have he' : (a:ℤ)*p.1 ≤(q:ℤ)*r.2 := by exact_mod_cast (Nat.mul_le_mul_left a hm).trans h
    have hn := mul_nonneg hmx (sub_nonneg.mpr he')
    rw [←hid] at hn
    have hh := sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hqz)
    exact_mod_cast hh
  · intro h
    have he' : (q:ℤ)*r.2 ≤(a:ℤ)*p.1 := by exact_mod_cast (Nat.mul_le_mul_left q (ordinate_reverse hq hm he)).trans h
    have hn := mul_nonpos_of_nonneg_of_nonpos hmx (sub_nonpos.mpr he')
    rw [←hid] at hn
    have hh := sub_nonpos.mp (nonpos_of_mul_nonpos_right hn hqz)
    exact_mod_cast hh

private def upperSide (a q : ℕ) (p : ℕ×ℕ) := decide (a*p.1 ≤ q*p.2)

/-- On either side of the vertex, the product and slope conditions hold at every intervening lattice point. -/
theorem half_line_between {X H M a q : ℕ} (hm : 0 < M) (hq : 0 < q) {p u r : ℕ×ℕ}
    (hp : p∈ambient X H M) (hr : r∈ambient X H M) (h₁ : p.1 ≤ u.1) (h₂ : u.1 ≤ r.1)
    (he₁ : intercept a q p=intercept a q u) (he₂ : intercept a q u=intercept a q r)
    (hside : upperSide a q p=upperSide a q r) :
    u∈ambient X H M ∧ upperSide a q u=upperSide a q p ∧ slope r ≤ slope u ∧ slope u ≤ slope p := by
  obtain ⟨hpI,hpP⟩ := mem_filter.mp hp
  obtain ⟨hrI,hrP⟩ := mem_filter.mp hr
  obtain ⟨hpM,hpN⟩ := mem_product.mp hpI
  obtain ⟨hrM,hrN⟩ := mem_product.mp hrI
  have hn₁ := ordinate_reverse hq h₁ he₁
  have hn₂ := ordinate_reverse hq h₂ he₂
  have hpm : 0 <(p.1:ℝ) := by exact_mod_cast hm.trans_le (mem_Ico.mp hpM).1
  have hum : 0 <(u.1:ℝ) := hpm.trans_le (Nat.cast_le.mpr h₁)
  have hI : u∈Ico M (2*M) ×ˢ Icc 1 ((X+H)/M) := mem_product.mpr
    ⟨mem_Ico.mpr ⟨(mem_Ico.mp hpM).1.trans h₁,h₂.trans_lt (mem_Ico.mp hrM).2⟩,
      mem_Icc.mpr ⟨(mem_Icc.mp hrN).1.trans hn₂,hn₁.trans (mem_Icc.mp hpN).2⟩⟩
  have hprodp := mem_Ioc.mp hpP
  have hprodr := mem_Ioc.mp hrP
  have hsr : slope r ≤ slope u := div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn₂) hum (Nat.cast_le.mpr h₂)
  have hsp : slope u ≤ slope p := div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn₁) hpm (Nat.cast_le.mpr h₁)
  by_cases h : a*p.1 ≤ q*p.2
  · have hpr : upperSide a q r=true := hside.symm.trans (by simp [upperSide,h])
    have hpos : a*r.1 ≤ q*r.2 := of_decide_eq_true hpr
    have hmid := (Nat.mul_le_mul_left a h₂).trans (hpos.trans (Nat.mul_le_mul_left q hn₂))
    exact ⟨mem_filter.mpr ⟨hI,mem_Ioc.mpr ⟨hprodp.1.trans_le ((product_order_on_line hq h₁ he₁).1 hmid),
      ((product_order_on_line hq h₂ he₂).1 hpos).trans hprodr.2⟩⟩,by simp [upperSide,hmid,h],hsr,hsp⟩
  · have hneg : q*p.2 < a*p.1 := lt_of_not_ge h
    have hmid := (Nat.mul_le_mul_left q hn₁).trans_lt (hneg.trans_le (Nat.mul_le_mul_left a h₁))
    exact ⟨mem_filter.mpr ⟨hI,mem_Ioc.mpr ⟨hprodr.1.trans_le ((product_order_on_line hq h₂ he₂).2 hmid.le),
      ((product_order_on_line hq h₁ he₁).2 hneg.le).trans hprodp.2⟩⟩,by simp [upperSide,h,not_le.mpr hmid],hsr,hsp⟩

/-- Each occupied half-line with an order-convex slope label is exactly one progression of spacing (q,-a). -/
theorem half_line_progression {X H M a q c : ℕ} (hM : 0 < M) (hq : 0 < q) (hcop : a.Coprime q)
    (label : ℕ×ℕ→ℚ) (horder : ∀ p∈ambient X H M, ∀ u∈ambient X H M, ∀ r∈ambient X H M,
      slope p ≤ slope u → slope u ≤ slope r → label p=label r → label u=label p)
    (v : ℚ) (side : Bool) :
    let F := (ambient X H M).filter (fun p => label p=v ∧ intercept a q p=c ∧ upperSide a q p=side)
    F.Nonempty → ∃ m n L : ℕ, 0 < L ∧ a*(L-1) ≤ n ∧ F=(range L).image (fun k => (m+q*k,n-a*k)) := by
  let F := (ambient X H M).filter (fun p => label p=v ∧ intercept a q p=c ∧ upperSide a q p=side)
  dsimp only
  intro hne
  have hi := hne.image Prod.fst
  obtain ⟨p,hp,hmin⟩ := mem_image.mp ((F.image Prod.fst).min'_mem hi)
  obtain ⟨r,hr,hmax⟩ := mem_image.mp ((F.image Prod.fst).max'_mem hi)
  have hlo (u : ℕ×ℕ) (hu : u∈F) : p.1 ≤ u.1 := hmin.le.trans ((F.image Prod.fst).min'_le _ (mem_image_of_mem Prod.fst hu))
  have hhi (u : ℕ×ℕ) (hu : u∈F) : u.1 ≤ r.1 := ((F.image Prod.fst).le_max' _ (mem_image_of_mem Prod.fst hu)).trans_eq hmax.symm
  obtain ⟨hpA,hlp,hcp,hsp⟩ := mem_filter.mp hp
  obtain ⟨hrA,hlr,hcr,hsr⟩ := mem_filter.mp hr
  obtain ⟨L,hL,hv⟩ := same_intercept hq hcop (hlo r hr) (hcr.trans hcp.symm)
  change r.1=p.1+q*L at hL
  change p.2=r.2+a*L at hv
  let pt := fun k : ℕ => (p.1+q*k,p.2-a*k)
  have hline (k : ℕ) (hk : k ≤ L) : intercept a q (pt k)=c := by
    have ha : a*k ≤ p.2 := (Nat.mul_le_mul_left a hk).trans (by omega)
    change q*(p.2-a*k)+a*(p.1+q*k)=c
    have he : q*p.2+a*p.1=c := hcp
    zify [ha] at he ⊢; linear_combination he
  refine ⟨p.1,p.2,L+1,Nat.zero_lt_succ _,by rw [Nat.add_sub_cancel]; omega,?_⟩
  ext u
  constructor
  · intro hu
    obtain ⟨_,_,huc,_⟩ := mem_filter.mp hu
    obtain ⟨k,hm,hn⟩ := same_intercept hq hcop (hlo u hu) (huc.trans hcp.symm)
    have hk : k ≤ L := by
      apply Nat.le_of_mul_le_mul_left _ hq
      have h := hhi u hu
      change u.1=p.1+q*k at hm
      omega
    exact mem_image.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),Prod.ext hm.symm (by change p.2-a*k=u.2; change p.2=u.2+a*k at hn; omega)⟩
  · intro hu
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
    have hkL := Nat.le_of_lt_succ (mem_range.mp hk)
    have hbetween : (pt k).1 ≤ r.1 := hL ▸ Nat.add_le_add_left (Nat.mul_le_mul_left q hkL) p.1
    obtain ⟨hm,hs,h₁,h₂⟩ := half_line_between hM hq hpA hrA (Nat.le_add_right p.1 (q*k)) hbetween
      (hcp.trans (hline k hkL).symm) ((hline k hkL).trans hcr.symm) (hsp.trans hsr.symm)
    exact mem_filter.mpr ⟨hm,(horder r hrA _ hm p hpA h₁ h₂ (hlr.trans hlp.symm)).trans hlr,hline k hkL,hs.trans hsp⟩

private theorem slope_rectangle {X H M Q m n a q B : ℝ} (hx : 0 < X) (hM : 0 < M) (hQ : 128 ≤ Q) (hq : 1 ≤ q)
    (hM2 : M^2 ≤ 16*X) (hm : M ≤ m) (hm' : m ≤ 2*M) (hprod : X ≤ m*n) (hprod' : m*n ≤ X+H)
    (hHX : H ≤ X) (hB : B ≤ 2*M/Q) (hl : q*n ≤ a*m+B) (hu : a*m ≤ q*n+B) :
    q*X/(8*M^2) ≤ a ∧ a ≤ 3*q*X/M^2 := by
  have hQp : 0 < Q := by linarith
  have hqp : 0 < q := by linarith
  have hmp := hM.trans_le hm
  have hBp : 0 ≤ B := by linarith only [hl,hu]
  have herror : B*m ≤ q*X/2 := calc
    _ ≤ (2*M/Q)*(2*M) := mul_le_mul hB hm' hmp.le (by positivity)
    _ = 4*M^2/Q := by ring
    _ ≤ (64*X)/Q := div_le_div_of_nonneg_right (by linarith only [hM2]) hQp.le
    _ ≤ (64*X)/128 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hQ
    _ ≤ q*X/2 := by linarith only [mul_le_mul_of_nonneg_right hq hx.le]
  have hamin : q*X/2 ≤ a*m^2 := by
    have hp := mul_le_mul_of_nonneg_left hprod hqp.le
    have he := mul_le_mul_of_nonneg_right hl hmp.le
    linarith only [hp,he,herror]
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ q*X/2).trans hamin) (sq_pos_of_pos hmp)
  have hsq : m^2 ≤ 4*M^2 := (pow_le_pow_left₀ hmp.le hm' 2).trans_eq (by ring)
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hamin,mul_le_mul_of_nonneg_left hsq ha]
  · apply (le_div_iff₀ (sq_pos_of_pos hM)).mpr
    have hp := mul_le_mul_of_nonneg_left hprod' hqp.le
    have he := mul_le_mul_of_nonneg_right hu hmp.le
    linarith only [hp,he,herror,mul_nonneg hqp.le hx.le,mul_le_mul_of_nonneg_left hHX hqp.le,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le hm 2) ha]

private theorem line_scale_budget {X H M Q q a B V : ℝ} (hx : 0 < X) (hh : 0 < H) (hm : 0 < M) (hQ : 0 < Q)
    (hq : 0 < q) (ha : 0 < a) (hB0 : 0 ≤ B) (hB : B ≤ 2*M/Q) (hV : 1 ≤ V) (hqQ : q ≤ Q) (hqlo : Q ≤ V*q)
    (hal : q*X/(8*M^2) ≤ a) (hau : a ≤ 3*q*X/M^2) (hbal : M^4 ≤ 256*X*H*Q^4) (hlen : 1 ≤ H*Q/M) :
    let L := H*Q/M
    1+(2*M)*(4*a*q*H+B^2)/(q*X) ≤ 4096*V*L ∧ 1+B/(a*q) ≤ 8192*V^2*L := by
  let L := H*Q/M
  dsimp only
  have hv : 0 < V := by linarith
  have hLp : 0 < L := by dsimp only [L]; positivity
  have hlv : L ≤ V*L := le_mul_of_one_le_left hLp.le hV
  have hmain : M^3/(X*Q^3) ≤ 256*L := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ hm
    calc _ = M^4 := by ring
         _ ≤ _ := hbal.trans_eq (by dsimp only [L]; field_simp)
  have hterm : 8*M*a*H/X ≤ 24*L := calc
    _ ≤ 8*M*(3*q*X/M^2)*H/X := by gcongr
    _ = 24*(H*q/M) := by field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqQ hh.le) hm.le) (by norm_num)
  have htail : (2*M)*B^2/(q*X) ≤ 2048*V*L := calc
    _ ≤ (2*M)*(2*M/Q)^2/(q*X) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hB 2) (by positivity)) (by positivity)
    _ = 8*(M^3/(X*Q^3))*(Q/q) := by field_simp; ring
    _ ≤ 8*(256*L)*V := mul_le_mul (mul_le_mul_of_nonneg_left hmain (by norm_num)) ((div_le_iff₀ hq).mpr hqlo) (by positivity) (by positivity)
    _ = _ := by ring
  have hlb : 1/a ≤ (8*M^2)/(q*X) := (div_le_div_iff₀ ha (mul_pos hq hx)).mpr (by
    have h := (div_le_iff₀ (by positivity : 0 < 8*M^2)).mp hal
    linarith only [h])
  have hrange : B/(a*q) ≤ 4096*V^2*L := calc
    _ = (B/q)*(1/a) := by ring
    _ ≤ ((2*M/Q)/q)*((8*M^2)/(q*X)) := mul_le_mul (div_le_div_of_nonneg_right hB hq.le) hlb (by positivity) (by positivity)
    _ = 16*(M^3/(X*Q^3))*(Q/q)^2 := by field_simp; ring
    _ ≤ 16*(256*L)*V^2 := mul_le_mul (mul_le_mul_of_nonneg_left hmain (by norm_num))
       (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hq).mpr hqlo) 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring
  constructor
  · have he : (2*M)*(4*a*q*H+B^2)/(q*X)=8*M*a*H/X+(2*M)*B^2/(q*X) := by field_simp; ring
    rw [he]
    change 1 ≤ L at hlen
    linarith only [hterm,htail,hlen,hlv]
  · have hu : 1 ≤ V^2 := one_le_pow₀ hV
    change 1 ≤ L at hlen
    linarith only [hrange,le_mul_of_one_le_left hLp.le hu,hlen]

private theorem decreasing_weight (f : ℕ→ℂ) (g : ℕ→ℝ) (hg : Antitone g) (hg0 : ∀ j,0 ≤ g j) (L : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hs : ∀ j ≤ L, ‖∑ k∈range j,f k‖ ≤ B) :
    ‖∑ k∈range L,(g k:ℂ)*f k‖ ≤ 3*g 0*B := by
  let a := fun j : ℕ => g 0-g j
  have ham : Monotone a := fun i j hij => sub_le_sub_left (hg hij) _
  have hpos (j : ℕ) : 0 ≤ a j := sub_nonneg.mpr (hg (Nat.zero_le _))
  have ha := goldbach_norm_weighted_prefix_le f a L B ham hpos hB hs
  simp only [Complex.real_smul] at ha
  have hid : (∑ k∈range L,(g k:ℂ)*f k)=(g 0:ℂ)*(∑ k∈range L,f k)-(∑ k∈range L,(a k:ℂ)*f k) := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro k _; dsimp only [a]; push_cast; ring
  rw [hid]
  apply (norm_sub_le ..).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hg0 _)]
  have hlast : a (L-1) ≤ g 0 := sub_le_self _ (hg0 _)
  have h := mul_le_mul_of_nonneg_left (hs L le_rfl) (hg0 0)
  linarith only [h,ha,mul_le_mul_of_nonneg_right hlast hB]

private theorem opposed_weights (f : ℕ→ℂ) (a b : ℕ→ℝ) (ha : Monotone a) (hb : Antitone b)
    (ha0 : ∀ j,0 ≤ a j) (hb0 : ∀ j,0 ≤ b j) (L : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ j ≤ L, ‖∑ k∈range j,f k‖ ≤ B) :
    ‖∑ k∈range L,(a k:ℂ)*(b k:ℂ)*f k‖ ≤ 6*a (L-1)*b 0*B := by
  have hp (j : ℕ) (hj : j ≤ L) := decreasing_weight f b hb hb0 j hB (fun k hk => hs k (hk.trans hj))
  have h := goldbach_norm_weighted_prefix_le (fun j => (b j:ℂ)*f j) a L (3*b 0*B) ha ha0 (by positivity [hb0 0]) hp
  simp only [Complex.real_smul,←mul_assoc] at h
  exact h.trans_eq (by ring)

private noncomputable def smoothPart (i b : ℕ) (s : ℝ) (n : ℕ) :=
  (Real.log (n:ℝ))^ShortAPSmoothedFactor.logDegree i*ShortAPDyadicPartition.smoothStep (((n:ℝ)/ShortAPDyadicPartition.scale b)/s)

private theorem smoothPart_nonneg (i b : ℕ) (s : ℝ) (n : ℕ) : 0 ≤ smoothPart i b s n :=
  mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) (Real.smoothTransition.nonneg _)

private theorem smoothPart_mono (i b : ℕ) {s : ℝ} (hs : 0 < s) : Monotone (smoothPart i b s) := by
  intro n m hnm
  apply mul_le_mul (pow_le_pow_left₀ (Real.log_natCast_nonneg _) (MinorArcs.log_mono_nat hnm) _)
  · apply Real.smoothTransition.monotone
    change (n:ℝ)/ShortAPDyadicPartition.scale b/s-1 ≤ (m:ℝ)/ShortAPDyadicPartition.scale b/s-1
    gcongr
    exact (ShortAPDyadicPartition.scale_pos b).le
  · exact Real.smoothTransition.nonneg _
  · exact pow_nonneg (Real.log_natCast_nonneg _) _

private theorem smoothPart_diff (U j i b : ℕ) (hi : i < j+1) {n : ℕ} (hn : 0 < n) :
    (ShortAPBoxedHB.boxFactor U j i b n:ℂ)=(smoothPart i b 1 n:ℂ)-(smoothPart i b 2 n:ℂ) := by
  have he := ShortAPSmoothedFactor.boxFactor_coeff (H:=U) (b:=b) hi hn
  change (ShortAPBoxedHB.boxFactor U j i b n:ℂ)=_ at he
  rw [he]
  simp only [smoothPart,ShortAPSmoothedFactor.smoothCutoff,ShortAPDyadicPartition.smoothWeight,div_one,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub,mul_sub]

/-- Two smooth factors on a primitive tangent progression are bounded by the largest initial quadratic sum. -/
theorem smooth_line_witness {X L m n q a : ℕ} (hX : 3 ≤ X) (hL : 0 < L)
    (hcoords : ∀ k < L, 0 < m+q*k ∧ m+q*k ≤ 3*X ∧ 0 < n-a*k ∧ n-a*k ≤ 3*X)
    (U j i i' b b' : ℕ) (hi : i < j+1) (hi' : i' < j+1) (w : ℂ) :
    ∃ t ≤ L, ‖∑ k∈range L,(ShortAPBoxedHB.boxFactor U j i b (m+q*k):ℂ)*(ShortAPBoxedHB.boxFactor U j i' b' (n-a*k):ℂ)*w^((m+q*k)*(n-a*k))‖ ≤
      216*(Real.log X)^2*‖∑ k∈range t,w^(((m:ℤ)+(k:ℤ)*q)*((n:ℤ)-(k:ℤ)*a))‖ := by
  let f := fun k : ℕ => w^((m+q*k)*(n-a*k))
  let F := fun t : ℕ => ‖∑ k∈range t,f k‖
  let J := range (L+1)
  have hj : J.Nonempty := ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨t,ht,hm⟩ := J.exists_max_image F hj
  have htL := Nat.le_of_lt_succ (mem_range.mp ht)
  have hpre (u : ℕ) (hu : u ≤ L) : ‖∑ k∈range u,f k‖ ≤ F t := hm u (mem_range.mpr (Nat.lt_succ_of_le hu))
  have hstart := hcoords 0 hL
  have hend := hcoords (L-1) (by omega)
  have hpow (n k : ℕ) (hn : n ≤ 3*X) (s : ℝ) (b : ℕ) : smoothPart k b s n ≤ 3*Real.log X :=
    (mul_le_of_le_one_right (pow_nonneg (Real.log_natCast_nonneg n) _) (Real.smoothTransition.le_one _)).trans
      (ShortPrimeWindows.log_degree_cap hX hn _ (ShortAPSmoothedFactor.logDegree_le_one _))
  let h := fun (s u : ℝ) => ∑ k∈range L,(smoothPart i b s (m+q*k):ℂ)*(smoothPart i' b' u (n-a*k):ℂ)*f k
  have bound (s u : ℝ) (hs : 0 < s) (hu : 0 < u) : ‖h s u‖ ≤ 54*(Real.log X)^2*F t := by
    let A := fun k => smoothPart i b s (m+q*k)
    let G := fun k => smoothPart i' b' u (n-a*k)
    have hA : Monotone A := fun k l hkl => smoothPart_mono i b hs (Nat.add_le_add_left (Nat.mul_le_mul_left q hkl) _)
    have hG : Antitone G := fun k l hkl => smoothPart_mono i' b' hu (Nat.sub_le_sub_left (Nat.mul_le_mul_left a hkl) _)
    apply (opposed_weights f A G hA hG (fun k => smoothPart_nonneg ..) (fun k => smoothPart_nonneg ..) L (norm_nonneg _) hpre).trans
    have hcap : A (L-1)*G 0 ≤ (3*Real.log X)*(3*Real.log X) := mul_le_mul (hpow _ i hend.2.1 s b)
      (hpow _ i' hstart.2.2.2 u b') (smoothPart_nonneg ..) (by positivity)
    calc _ = 6*(A (L-1)*G 0)*F t := by ring
         _ ≤ 6*((3*Real.log X)*(3*Real.log X))*F t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (by norm_num)) (norm_nonneg _)
         _ = _ := by ring
  have heq : (∑ k∈range L,(ShortAPBoxedHB.boxFactor U j i b (m+q*k):ℂ)*(ShortAPBoxedHB.boxFactor U j i' b' (n-a*k):ℂ)*f k) =
      (h 1 1-h 1 2)-(h 2 1-h 2 2) := by
    dsimp only [h]
    simp only [←sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    have hc := hcoords k (mem_range.mp hk)
    rw [smoothPart_diff U j i b hi hc.1,smoothPart_diff U j i' b' hi' hc.2.2.1]
    ring
  have hh := (norm_sub_le (h 1 1-h 1 2) (h 2 1-h 2 2)).trans (add_le_add (norm_sub_le ..) (norm_sub_le ..))
  have hcast (k : ℕ) (hk : k < L) : w^(((m:ℤ)+(k:ℤ)*q)*((n:ℤ)-(k:ℤ)*a))=f k := by
    have hka : a*k ≤ n := by have := (hcoords k hk).2.2.1; omega
    change _=w^((m+q*k)*(n-a*k))
    rw [←zpow_natCast]
    congr 1
    rw [Nat.cast_mul,Nat.cast_sub hka,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    ring
  have ht' : (∑ k∈range t,w^(((m:ℤ)+(k:ℤ)*q)*((n:ℤ)-(k:ℤ)*a)))=∑ k∈range t,f k :=
    sum_congr rfl (fun k hk => hcast k ((mem_range.mp hk).trans_le htL))
  refine ⟨t,htL,?_⟩
  rw [ht']
  change ‖∑ k∈range L,(ShortAPBoxedHB.boxFactor U j i b (m+q*k):ℂ)*(ShortAPBoxedHB.boxFactor U j i' b' (n-a*k):ℂ)*f k‖ ≤ 216*(Real.log X)^2*F t
  rw [heq]
  linarith only [hh,bound 1 1 (by norm_num) (by norm_num),bound 1 2 (by norm_num) (by norm_num),
    bound 2 1 (by norm_num) (by norm_num),bound 2 2 (by norm_num) (by norm_num)]

private noncomputable def pairWeight (U j i i' b b' : ℕ) (w : ℂ) (p : ℕ×ℕ) :=
  (ShortAPBoxedHB.boxFactor U j i b p.1:ℂ)*(ShortAPBoxedHB.boxFactor U j i' b' p.2:ℂ)*w^(p.1*p.2)

/-- The weighted sum in an occupied direction has one quadratic subinterval witnessing its size. -/
theorem tangent_row_witness {X H M a q B G : ℕ} (hx : 0 < X) (hM : 0 < M) (ha : 0 < a) (hq : 0 < q)
    (hcop : a.Coprime q) (hG : 3 ≤ G) (label : ℕ×ℕ→ℚ) (horder : ∀ p∈ambient X H M, ∀ u∈ambient X H M, ∀ r∈ambient X H M,
      slope p ≤ slope u → slope u ≤ slope r → label p=label r → label u=label p)
    (v : ℚ) (U j i i' b b' : ℕ) (hi : i < j+1) (hi' : i' < j+1) (w : ℂ) :
    let R := (ambient X H M).filter (fun p => label p=v)
    R.Nonempty → (∀ p∈R, Nat.dist (q*p.2) (a*p.1) ≤ B ∧ p.1 ≤ 3*G ∧ p.2 ≤ 3*G) →
    ∃ m n t : ℕ, t ≤ B/(a*q)+1 ∧ ‖∑ p∈R,pairWeight U j i i' b b' w p‖ ≤
      (1+(2*(M:ℝ))*(4*(a:ℝ)*q*H+(B:ℝ)^2)/((q:ℝ)*X))*(432*(Real.log G)^2)*
        ‖∑ k∈range t,w^(((m:ℤ)+(k:ℤ)*q)*((n:ℤ)-(k:ℤ)*a))‖ := by
  let A := ambient X H M
  let R := A.filter (fun p => label p=v)
  let h := pairWeight U j i i' b b' w
  let key := fun p : ℕ×ℕ => (intercept a q p,upperSide a q p)
  let K := R.image key
  let fiber := fun c => R.filter (fun p => key p=c)
  let τ := tangentRegion X H M a q B
  let C := τ.image (intercept a q)
  dsimp only
  intro hR hd
  have hsub : R ⊆ τ := by
    intro p hp
    have hg := mem_filter.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨hg.1,hg.2,(hd p hp).1⟩
  have hk : K ⊆ C ×ˢ (univ : Finset Bool) := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_image_of_mem _ (hsub hp),mem_univ _⟩
  have hK : (K.card:ℝ) ≤ (C.card:ℝ)*2 := by
    have ht := card_le_card hk
    simp only [card_product,card_univ,Fintype.card_bool] at ht
    exact_mod_cast ht
  obtain ⟨c,hc,hmax⟩ := K.exists_max_image (fun u => ‖∑ p∈fiber u,h p‖) (hR.image key)
  have hsum : ‖∑ p∈R,h p‖ ≤ (K.card:ℝ)*‖∑ p∈fiber c,h p‖ := by
    have he : (∑ u∈K,∑ p∈fiber u,h p)=∑ p∈R,h p := sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem key hp) h
    rw [←he]
    apply (norm_sum_le ..).trans
    exact (sum_le_sum hmax).trans_eq (by rw [sum_const,nsmul_eq_mul])
  have hEq : fiber c=A.filter (fun p => label p=v ∧ intercept a q p=c.1 ∧ upperSide a q p=c.2) := by
    ext p; simp only [fiber,R,mem_filter,key,Prod.ext_iff]; tauto
  have hne : (fiber c).Nonempty := by
    obtain ⟨p,hp,he⟩ := mem_image.mp hc
    exact ⟨p,mem_filter.mpr ⟨hp,he⟩⟩
  obtain ⟨m,n,L,hL,_,hpoints⟩ := half_line_progression hM hq hcop label horder v c.2 (c:=c.1) (hEq ▸ hne)
  have him : fiber c=(range L).image (fun k => (m+q*k,n-a*k)) := hEq.trans hpoints
  have hinj : Function.Injective (fun k : ℕ => (m+q*k,n-a*k)) := by
    intro k l hkl
    have he := congrArg Prod.fst hkl
    change m+q*k=m+q*l at he
    exact Nat.mul_left_cancel hq (Nat.add_left_cancel he)
  have hLc : L ≤ B/(a*q)+1 := by
    have hs : fiber c ⊆ τ.filter (fun p => intercept a q p=c.1) := by
      intro p hp
      obtain ⟨hr,hp'⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hsub hr,congrArg Prod.fst hp'⟩
    have hh := (card_le_card hs).trans (points_on_line ha hq hcop)
    rwa [him,card_image_of_injective _ hinj,card_range] at hh
  have hwhere (k : ℕ) (hk : k < L) : 0 < m+q*k ∧ m+q*k ≤ 3*G ∧ 0 < n-a*k ∧ n-a*k ≤ 3*G := by
    let z := (m+q*k,n-a*k)
    have hmem : z∈fiber c := him ▸ (mem_image_of_mem _ (mem_range.mpr hk))
    have hr := (mem_filter.mp hmem).1
    have hpos := mem_product.mp (mem_filter.mp (mem_filter.mp hr).1).1
    exact ⟨hM.trans_le (mem_Ico.mp hpos.1).1,(hd z hr).2.1,(mem_Icc.mp hpos.2).1,(hd z hr).2.2⟩
  obtain ⟨t,ht,hw⟩ := smooth_line_witness hG hL hwhere U j i i' b b' hi hi' w
  have hcell : (∑ p∈fiber c,h p)=∑ k∈range L,h (m+q*k,n-a*k) := by
    rw [him,sum_image (fun u _ v _ h => hinj h)]
  have hc_bound := intercept_count (X:=X) (H:=H) (M:=M) (a:=a) (q:=q) (B:=B) hx hq
  refine ⟨m,n,t,ht.trans hLc,hsum.trans ?_⟩
  rw [hcell]
  change (K.card:ℝ)*‖∑ k∈range L,(ShortAPBoxedHB.boxFactor U j i b (m+q*k):ℂ)*(ShortAPBoxedHB.boxFactor U j i' b' (n-a*k):ℂ)*w^((m+q*k)*(n-a*k))‖ ≤ _
  apply (mul_le_mul (hK.trans (mul_le_mul_of_nonneg_right hc_bound (by norm_num))) hw (norm_nonneg _) (by positivity)).trans_eq
  ring

private theorem rich_directions {ι : Type*} [DecidableEq ι] (D : Finset ι) (g : ι→ℝ) {N H P L : ℝ}
    (hP : 4 ≤ P) (hL : 0 < L) (hN : 0 ≤ N) (hD : (D.card:ℝ) ≤ N) (hbudget : N*L^2 ≤ P*H)
    (hcap : ∀ u∈D,g u ≤ P^3*L) (hsum : H/P ≤ (P^3*L)*(∑ u∈D,g u)) :
    N/P^9 ≤ ((D.filter (fun u => L/P^7 ≤ g u)).card:ℝ) := by
  let G := D.filter (fun u => L/P^7 ≤ g u)
  have hp : 0 < P := by linarith
  have hp1 : 1 ≤ P := by linarith
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right ((mul_nonneg hN (sq_nonneg L)).trans hbudget) hp
  have hgood : (∑ u∈G,g u) ≤ G.card*(P^3*L) := (sum_le_sum (s:=G) (fun u hu => hcap u (mem_filter.mp hu).1)).trans_eq (by rw [sum_const,nsmul_eq_mul])
  have hweak : (∑ u∈D \ G,g u) ≤ N*(L/P^7) := calc
    _ ≤ ∑ _u∈D \ G,L/P^7 := sum_le_sum (fun u hu => (lt_of_not_ge (fun he => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,he⟩))).le)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hD) (by positivity)
  have split := sum_sdiff (f:=g) (show G ⊆ D from filter_subset ..)
  have htotal := hsum.trans (mul_le_mul_of_nonneg_left (show (∑ u∈D,g u) ≤ G.card*(P^3*L)+N*(L/P^7) by linarith only [hgood,hweak,split]) (by positivity))
  have hsmall : (P^3*L)*(N*(L/P^7)) ≤ H/(2*P) := calc
    _ = (N*L^2)/P^4 := by field_simp
    _ ≤ (P*H)/P^4 := div_le_div_of_nonneg_right hbudget (pow_nonneg hp.le _)
    _ = H/P^3 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left hH (by positivity) (by
          have hs := one_le_pow₀ hp1 (n:=2); have he := pow_le_pow_right₀ hp1 (by norm_num : 1 ≤ 2)
          rw [pow_one] at he
          rw [show 3=2+1 by decide,pow_succ P 2]
          exact mul_le_mul_of_nonneg_right (by linarith) hp.le)
  have hstrong : H/(2*P) ≤ (G.card:ℝ)*(P^6*L^2) := by
    have he : H/P=H/(2*P)+H/(2*P) := by ring
    linarith only [htotal,hsmall,he]
  apply (div_le_iff₀ (pow_pos hp _)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hL)
  have h := (div_le_iff₀ (by positivity : 0 < 2*P)).mp hstrong
  calc _ ≤ P*H := hbudget
       _ ≤ P*((G.card:ℝ)*(P^6*L^2)*(2*P)) := mul_le_mul_of_nonneg_left h hp.le
       _ = ((G.card:ℝ)*(2*P^8))*L^2 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
         rw [show 9=8+1 by decide,pow_succ P 8]; linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ P by linarith) (pow_nonneg hp.le 8)]) (Nat.cast_nonneg G.card)) (sq_nonneg _)

private def rationalKey (v : ℚ) : ℕ×ℕ := (v.num.natAbs,v.den)

private theorem ratkey_injective {D : Finset ℚ} (hpos : ∀ v∈D,0 ≤ v.num) :
    Set.InjOn rationalKey (↑D:Set ℚ) := by
  intro a ha b hb he
  have hn := congrArg Prod.fst he
  have hd := congrArg Prod.snd he
  change a.num.natAbs=b.num.natAbs at hn
  change a.den=b.den at hd
  have hnum : a.num=b.num := by
    have hh := congrArg (fun z : ℕ => (z:ℤ)) hn
    rwa [Int.natAbs_of_nonneg (hpos a ha),Int.natAbs_of_nonneg (hpos b hb)] at hh
  calc a = (a.num:ℚ)/a.den := a.num_div_den.symm
       _ = (b.num:ℚ)/b.den := by rw [hnum,hd]
       _ = b := b.num_div_den

set_option maxRecDepth 2048 in
private theorem quadratic_direction {P L : ℝ} (hP : 100000 ≤ P) (hL : P^133 ≤ L)
    {a b m n t : ℕ} (ht : (t:ℝ) ≤ P^3*L) {w : ℂ} (hw : ‖w‖=1)
    (hlarge : L/P^7 ≤ ‖∑ k∈range t,w^(((m:ℤ)+(k:ℤ)*a)*((n:ℤ)-(k:ℤ)*b))‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ P^105 ∧ ‖(w^(2*q))^(a*b)-1‖ ≤ P^160/L^2 := by
  let δ := 1/P^10
  let r := MinorArcs.Spectrum.recurrenceSize (δ^2/8)
  have hp : 0 < P := by linarith
  have hp1 : 1 ≤ P := by linarith
  have hl : 0 < L := lt_of_lt_of_le (show 0 < P^(133:ℕ) from pow_pos hp _) hL
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ ≤ 1 := (div_le_one (pow_pos hp 10)).mpr (one_le_pow₀ hp1)
  have hunit (s : ℤ) : ‖w^s‖=1 := by rw [norm_zpow,hw,one_zpow]
  have hsum : ‖∑ k∈range t,w^(((m:ℤ)+(k:ℤ)*a)*((n:ℤ)-(k:ℤ)*b))‖ ≤ t := (norm_sum_le ..).trans_eq (by simp only [hunit,sum_const,card_range,nsmul_eq_mul,mul_one])
  have hmin := hlarge.trans hsum
  have htp := (div_pos hl (pow_pos hp 7)).trans_le hmin
  have ht' : 0 < t := by exact_mod_cast htp
  have hδlen : δ*(t:ℝ) ≤ L/P^7 := (mul_le_mul_of_nonneg_left ht hδ.le).trans_eq (by dsimp only [δ]; field_simp)
  have hp20 : 1 ≤ P^20 := one_le_pow₀ hp1
  have hden : 78337 ≤ 8*P^20 := by
    have he := pow_le_pow_right₀ hp1 (by norm_num : 1 ≤ 20)
    rw [pow_one] at he; linarith
  have hrec : (r:ℝ) ≤ P^105 := calc
    _ = (MinorArcs.Spectrum.recurrenceSize (1/(8*P^20)):ℝ) := by change (MinorArcs.Spectrum.recurrenceSize (δ^2/8):ℝ)=_; rw [show δ^2/8=1/(8*P^20) by dsimp only [δ]; field_simp]
    _ ≤ (8*P^20)^5 := MinorArcs.Spectrum.recurrence_size_upper hden
    _ ≤ (P^21)^5 := pow_le_pow_left₀ (by positivity) (by
       rw [show 21=20+1 by decide,pow_succ P 20]; linarith only [mul_le_mul_of_nonneg_right (show 8 ≤ P by linarith) (pow_nonneg hp.le 20)]) _
    _ = _ := by rw [←pow_mul]
  have hn : 32 ≤ δ^2*(t:ℝ) := calc
    _ ≤ P^28/P^27 := by rw [show 28=27+1 by decide,pow_succ P 27]; field_simp; linarith
    _ ≤ L/P^27 := div_le_div_of_nonneg_right ((pow_le_pow_right₀ hp1 (by norm_num : 28 ≤ 133)).trans hL) (pow_nonneg hp.le _)
    _ = δ^2*(L/P^7) := by dsimp only [δ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hmin (sq_nonneg _)
  have hroom : (r:ℝ)*(16/(δ^2*t)) ≤ 1/2 := calc
    _ ≤ P^105*(16/(δ^2*(L/P^7))) := mul_le_mul hrec
         (div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hmin (sq_nonneg δ))) (by positivity) (by positivity)
    _ = 16*P^132/L := by dsimp only [δ]; field_simp
    _ ≤ 1/2 := (div_le_iff₀ hl).mpr (by
         have hh : 32*P^132 ≤ L := (mul_le_mul_of_nonneg_right (show 32 ≤ P by linarith) (pow_nonneg hp.le 132)).trans
           (by simpa only [pow_succ P 132,mul_comm P (P^132)] using hL)
         linarith only [hh])
  obtain ⟨q,hq,hqb,hφ⟩ := QuadraticWindow.hyperbola_line_inverse ht' hδ hδ1 hn hroom (m:ℤ) n a b hw (hδlen.trans hlarge)
  have hqcap : (q:ℝ) ≤ P^105 := (Nat.cast_le.mpr hqb.le).trans hrec
  have hid : (w^(2*q))^(a*b)=w^((2:ℤ)*a*b*q) := by
    rw [←pow_mul,←zpow_natCast]
    congr 1; push_cast; ring
  refine ⟨q,hq,hqcap,?_⟩
  rw [hid]
  apply hφ.trans
  calc _ ≤ 512*P^105/(δ^4*(L/P^7)^2) := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hqcap (by norm_num))
           (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmin 2) (pow_nonneg hδ.le _))
       _ = 512*P^159/L^2 := by dsimp only [δ]; field_simp
       _ ≤ _ := div_le_div_of_nonneg_right (by rw [show 160=159+1 by decide,pow_succ P 159]; linarith only [mul_le_mul_of_nonneg_right (show 512 ≤ P by linarith) (pow_nonneg hp.le 159)]) (sq_nonneg _)

private theorem recurrence_cap {P η : ℝ} {b : ℕ} (hP : 100000 ≤ P) (hη : 0 < η) (hlo : 1/P^b ≤ η) (hhi : η ≤ 1/P) :
    (MinorArcs.Spectrum.recurrenceSize (η/2):ℝ) ≤ P^((b+1)*5) := by
  have hp : 0 < P := by linarith
  have h : η*P ≤ 1 := (le_div_iff₀ hp).mp hhi
  have hin : 1 ≤ η*P^b := (div_le_iff₀ (pow_pos hp _)).mp hlo
  have hz : 78337 ≤ 2/η := (le_div_iff₀ hη).mpr (by linarith only [h,mul_le_mul_of_nonneg_right (show 78337 ≤ P by linarith) hη.le])
  have hu : 2/η ≤ P^(b+1) := (div_le_iff₀ hη).mpr (by
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hin (by linarith : 0 ≤ P),hP])
  have he : η/2=1/(2/η) := by field_simp
  rw [he,pow_mul]
  exact (MinorArcs.Spectrum.recurrence_size_upper hz).trans (pow_le_pow_left₀ (by positivity) hu _)

set_option maxRecDepth 4096 in
/-- A dense rectangle of large quadratic sums forces the original unit phase close to a short period at the full window precision. -/
private theorem dense_tangent_period {U Q H : ℕ} (hU : 0 < U) (hQ : 0 < Q) (hH : 0 < H) {P L : ℝ}
    (hp : 100000 ≤ P) (hL : P^10000 ≤ L) (hUbig : P^10000 ≤ U) (hQbig : P^10000 ≤ Q)
    (hfull : (H:ℝ) ≤ P*((U:ℝ)*Q*L^2)) (D : Finset (ℕ×ℕ))
    (hD : D ⊆ Ico 1 (1+U) ×ˢ Ico 1 (1+Q)) (hsize : (U:ℝ)*Q/P^9 ≤ D.card) {w : ℂ} (hw : ‖w‖=1)
    (hhit : ∀ z∈D, ∃ m n t : ℕ, (t:ℝ) ≤ P^3*L ∧ L/P^7 ≤ ‖∑ k∈range t,w^(((m:ℤ)+(k:ℤ)*z.1)*((n:ℤ)-(k:ℤ)*z.2))‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ P^6000 ∧ ‖w^q-1‖ ≤ P^6000/H := by
  have hp1 : 1 ≤ P := by linarith
  have hpp : 0 < P := by linarith
  have positive_bound (n : ℕ) (h : P^n ≤ L) : 0 < L := (pow_pos hpp n).trans_le h
  have hl : 0 < L := positive_bound 10000 hL
  have hu : 0 < (U:ℝ) := by exact_mod_cast hU
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  let ε := P^160/L^2
  let δ := 1/P^116
  let r := MinorArcs.Spectrum.recurrenceSize (δ/2)
  let d := δ/(r:ℝ)
  let s := MinorArcs.Spectrum.recurrenceSize (d/2)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hδ1 : δ ≤ 1/P := div_le_div_of_nonneg_left (by norm_num) hpp (by simpa only [pow_one] using pow_le_pow_right₀ hp1 (by norm_num : 1 ≤ 116))
  have hr : 0 < r := Nat.zero_lt_succ _
  have hrr : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hrc : (r:ℝ) ≤ P^600 := (recurrence_cap (b:=116) hp hδ le_rfl hδ1).trans (pow_le_pow_right₀ hp1 (by norm_num))
  have hdp : 0 < d := div_pos hδ (by exact_mod_cast hr)
  have hdl : 1/P^720 ≤ d := by
    apply (le_div_iff₀ (by exact_mod_cast hr : 0 < (r:ℝ))).mpr
    calc _ ≤ (1/P^720)*P^600 := mul_le_mul_of_nonneg_left hrc (by positivity)
         _ = 1/P^120 := by field_simp
         _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (pow_pos hpp _) (pow_le_pow_right₀ hp1 (by norm_num : 116 ≤ 120))
  have hdu : d ≤ 1/P := (div_le_self hδ.le hrr).trans hδ1
  have hsc : (s:ℝ) ≤ P^3700 := (recurrence_cap hp hdp hdl hdu).trans (pow_le_pow_right₀ hp1 (by norm_num))
  have hne : D.Nonempty := card_pos.mp (by exact_mod_cast (div_pos (mul_pos hu hq) (pow_pos hpp 9)).trans_le hsize)
  let I := Icc 1 ⌊P^105⌋₊
  let close := fun (z : ℕ×ℕ) (j : ℕ) => ‖(w^(2*j))^(z.1*z.2)-1‖ ≤ ε
  obtain ⟨k,hk,F,hFD,hFc,hrows⟩ := ShortPrimeWindows.common_choice D I hne close (fun z hz => by
    obtain ⟨m,n,t,ht,he⟩ := hhit z hz
    obtain ⟨k,hk,hkl,hg⟩ := quadratic_direction hp ((pow_le_pow_right₀ hp1 (by norm_num : 133 ≤ 10000)).trans hL) ht hw he
    exact ⟨k,mem_Icc.mpr ⟨hk,Nat.le_floor hkl⟩,hg⟩)
  have hkpos := (mem_Icc.mp hk).1
  have hkb := (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans (Nat.floor_le (pow_nonneg hpp.le 105))
  have hI : (I.card:ℝ) ≤ P^105 := by simpa only [I,Nat.card_Icc,Nat.add_sub_cancel] using Nat.floor_le (pow_nonneg hpp.le 105)
  let rows := fun a : ℕ => (Ico 1 (1+Q)).filter (fun b => (a,b)∈F)
  have heq : (∑ a∈Ico 1 (1+U),((rows a).card:ℝ))=(F.card:ℝ) := by
    have hset : ((Ico 1 (1+U) ×ˢ Ico 1 (1+Q)).filter (fun p => p∈F))=F := by
      ext z; simp only [mem_filter,and_iff_right_iff_imp]; exact fun hz => hD (hFD hz)
    have h := MinorArcs.Spectrum.incidence_rows (Ico 1 (1+U)) (Ico 1 (1+Q)) (fun a b => (a,b)∈F)
    rw [hset] at h
    exact_mod_cast h.symm
  have hden : 2*δ*(U:ℝ)*Q ≤ ∑ a∈Ico 1 (1+U),((rows a).card:ℝ) := by
    rw [heq]
    have h' : (D.card:ℝ) ≤ (I.card:ℝ)*F.card := by exact_mod_cast hFc
    have hF := (div_le_iff₀ (pow_pos hpp 9)).mp (hsize.trans (h'.trans (mul_le_mul_of_nonneg_right hI (Nat.cast_nonneg F.card))))
    have h2 : (2:ℝ) ≤ P^2 := (by linarith : (2:ℝ) ≤ P).trans (by simpa only [pow_one] using pow_le_pow_right₀ hp1 (by norm_num : 1 ≤ 2))
    change 2*(1/P^116)*(U:ℝ)*Q ≤ _
    calc _ = 2*((U:ℝ)*Q)/P^116 := by ring
         _ ≤ 2*((P^105*F.card)*P^9)/P^116 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF (by norm_num)) (pow_nonneg hpp.le _)
         _ = (2/P^2)*F.card := by field_simp
         _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one (pow_pos hpp _)).mpr h2)
  have hu' : 4 ≤ d*U := calc
    _ ≤ P := by linarith
    _ = (1/P^720)*P^721 := by field_simp
    _ ≤ _ := mul_le_mul hdl ((pow_le_pow_right₀ hp1 (by norm_num : 721 ≤ 10000)).trans hUbig) (pow_nonneg hpp.le _) hdp.le
  have hq' : 4 ≤ δ*Q := calc
    _ ≤ P := by linarith
    _ = δ*P^117 := by dsimp only [δ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hp1 (by norm_num : 117 ≤ 10000)).trans hQbig) hδ.le
  have hεs : ε ≤ 1/P^5000 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hl) (pow_pos hpp _)).mpr
    rw [one_mul,←pow_add]
    apply ((pow_le_pow_right₀ hp1 (by norm_num : 160+5000 ≤ 10000)).trans hL).trans
    have hl1 := (one_le_pow₀ hp1 (n:=10000)).trans hL
    simpa only [sq] using le_mul_of_one_le_left hl.le hl1
  have hfirst : (r:ℝ)*(2*ε) ≤ 1/2 := calc
    _ ≤ P^600*(2*(1/P^5000)) := mul_le_mul hrc (mul_le_mul_of_nonneg_left hεs (by norm_num)) (by positivity) (by positivity)
    _ = 2/P^4400 := by field_simp
    _ ≤ 1/2 := (div_le_div_iff₀ (pow_pos hpp _) (by norm_num : (0:ℝ) < 2)).mpr (by
       have h := pow_le_pow_right₀ hp1 (by norm_num : 1 ≤ 4400); rw [pow_one] at h; linarith)
  have hsecond : (s:ℝ)*(32*r*ε/(δ*Q)) ≤ 1/2 := calc
    _ ≤ (s:ℝ)*(32*r*ε) := mul_le_mul_of_nonneg_left (div_le_self (by positivity) (by linarith only [hq'])) (Nat.cast_nonneg _)
    _ ≤ P^3700*(32*P^600*(1/P^5000)) := mul_le_mul hsc (mul_le_mul (mul_le_mul_of_nonneg_left hrc (by norm_num)) hεs hε (by positivity)) (by positivity) (by positivity)
    _ = 32/P^700 := by field_simp
    _ ≤ 1/2 := (div_le_div_iff₀ (pow_pos hpp _) (by norm_num : (0:ℝ) < 2)).mpr (by
       have h := pow_le_pow_right₀ hp1 (by norm_num : 1 ≤ 700); rw [pow_one] at h; linarith)
  obtain ⟨u,hu',huc,hφ⟩ := QuadraticWindow.rectangular_recurrence hU hQ hδ (hδ1.trans ((div_le_one hpp).mpr hp1)) hε
    rows (fun a _ => filter_subset ..) hden (by rw [norm_pow,hw,one_pow] : ‖w^(2*k)‖=1)
    (fun a _ b hb => hrows (a,b) (mem_filter.mp hb).2) hq' hfirst hu' hsecond
  have huCap : (u:ℝ) ≤ P^4300 := (Nat.cast_le.mpr huc.le).trans (calc
    (((r*s:ℕ):ℝ)) ≤ P^600*P^3700 := by rw [Nat.cast_mul]; exact mul_le_mul hrc hsc (Nat.cast_nonneg _) (pow_nonneg hpp.le _)
    _ = _ := by rw [←pow_add])
  have hperiod : ((2*k*u:ℕ):ℝ) ≤ P^6000 := calc
    _ ≤ (P*P^105)*P^4300 := by push_cast; exact mul_le_mul (mul_le_mul (by linarith) hkb (Nat.cast_nonneg k) hpp.le) huCap (Nat.cast_nonneg _) (by positivity)
    _ = P^4406 := by ring
    _ ≤ _ := pow_le_pow_right₀ hp1 (by norm_num)
  refine ⟨2*k*u,Nat.mul_pos (Nat.mul_pos (by decide) hkpos) hu',hperiod,?_⟩
  rw [pow_mul]
  apply (le_div_iff₀ hh).mpr
  apply (mul_le_mul_of_nonneg_right hφ hh.le).trans
  calc _ ≤ (256*P^4300*ε/(δ*(1/P^720)*U*Q))*(P*((U:ℝ)*Q*L^2)) := mul_le_mul
        (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huCap (by norm_num)) hε) (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdl hδ.le) hu.le) hq.le))
        hfull hh.le (by positivity)
       _ = 256*P^5297 := by dsimp only [ε,δ]; field_simp
       _ ≤ P^5298 := by rw [show 5298=5297+1 by decide,pow_succ P 5297]; linarith only [mul_le_mul_of_nonneg_right (show 256 ≤ P by linarith) (pow_nonneg hpp.le 5297)]
       _ ≤ _ := pow_le_pow_right₀ hp1 (by norm_num)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
/-- Summing all well-separated rational directions in a product window forces a short period unless the sum is small. -/
theorem wide_direction_period {X H t M Q U G : ℕ} (hX : 0 < X) (hH : 0 < H) (hM : 0 < M) (ht : t ≤ H) (hHX : H ≤ X)
    (hG : 3 ≤ G) (hXG : X+t ≤ 3*G) {P V L : ℝ} (hP : 100000 ≤ P) (hV : 1 ≤ V) (hVP : V ≤ P)
    (hweight : 432*(Real.log G)^2 ≤ P) (hQ : 128 ≤ Q) (hM2 : (M:ℝ)^2 ≤ 16*X)
    (hU : 3*(Q:ℝ)*X/(M:ℝ)^2 ≤ U) (hL : L=(H:ℝ)*Q/M)
    (hbal : (M:ℝ)^4 ≤ 256*(X:ℝ)*H*(Q:ℝ)^4) (hQL : P^10000 ≤ Q) (hUL : P^10000 ≤ U) (hLL : P^10000 ≤ L)
    (hslots : (U:ℝ)*Q*L^2 ≤ P*H) (hcapacity : (H:ℝ) ≤ P*((U:ℝ)*Q*L^2))
    (label : ℕ×ℕ→ℚ) (hlabel : ∀ p∈ambient X t M,(label p).den ≤ Q ∧ 0 ≤ (label p).num ∧
      (label p).num.natAbs.Coprime (label p).den ∧ Nat.dist ((label p).den*p.2) ((label p).num.natAbs*p.1) ≤ p.1/Q)
    (horder : ∀ p∈ambient X t M, ∀ u∈ambient X t M, ∀ r∈ambient X t M,
      slope p ≤ slope u → slope u ≤ slope r → label p=label r → label u=label p)
    (Z j i i' b b' : ℕ) (hi : i < j+1) (hi' : i' < j+1) {w : ℂ} (hw : ‖w‖=1) :
    let A := (ambient X t M).filter (fun p => (Q:ℝ) ≤ V*(label p).den)
    ‖∑ p∈A,pairWeight Z j i i' b b' w p‖ ≤ P^7*H ∧
    ((H:ℝ)/P ≤ ‖∑ p∈A,pairWeight Z j i i' b b' w p‖ → ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ P^6000 ∧ ‖w^k-1‖ ≤ P^6000/H) := by
  let W := ambient X t M
  let A := W.filter (fun p => (Q:ℝ) ≤ V*(label p).den)
  let D := A.image label
  let B := 2*M/Q
  let f := pairWeight Z j i i' b b' w
  let J := Ico 1 (1+U) ×ˢ Ico 1 (1+Q)
  dsimp only
  have hp : 0 < P := by linarith
  have hp1 : 1 ≤ P := by linarith
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hq0 : 0 < Q := by omega
  have hqr : 128 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hpr : 1 ≤ P^10000 := one_le_pow₀ hp1
  have hUpos : 0 < U := by exact_mod_cast (show 0 < (U:ℝ) from zero_lt_one.trans_le (hpr.trans hUL))
  have hl := zero_lt_one.trans_le (hpr.trans hLL)
  have hBL : (B:ℝ) ≤ 2*(M:ℝ)/Q := (Nat.cast_div_le (α:=ℝ) (m:=2*M) (n:=Q)).trans_eq (by push_cast; rfl)
  have hloc (p : ℕ×ℕ) (hp : p∈W) : 0 < p.1 ∧ p.1 ≤ 3*G ∧ 0 < p.2 ∧ p.2 ≤ 3*G ∧
      Nat.dist ((label p).den*p.2) ((label p).num.natAbs*p.1) ≤ B := by
    obtain ⟨hg,hw⟩ := mem_filter.mp hp
    obtain ⟨hm',hn'⟩ := mem_product.mp hg
    have hmp := hM.trans_le (mem_Ico.mp hm').1
    have hnp := (mem_Icc.mp hn').1
    have hu := (mem_Ioc.mp hw).2.trans hXG
    exact ⟨hmp,(Nat.le_mul_of_pos_right _ hnp).trans hu,hnp,(Nat.le_mul_of_pos_left _ hmp).trans hu,
      (hlabel p hp).2.2.2.trans (Nat.div_le_div_right (mem_Ico.mp hm').2.le)⟩
  have hdir (v : ℚ) (hv : v∈D) : 0 ≤ v.num ∧ 0 < v.num.natAbs ∧ v.num.natAbs ≤ U ∧ v.den ≤ Q ∧ v.num.natAbs.Coprime v.den ∧
      (Q:ℝ) ≤ V*v.den ∧ (v.den:ℝ)*X/(8*(M:ℝ)^2) ≤ v.num.natAbs ∧ (v.num.natAbs:ℝ) ≤ 3*(v.den:ℝ)*X/(M:ℝ)^2 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨hpW,hw'⟩ := mem_filter.mp hp
    obtain ⟨hpair,hwindow⟩ := mem_filter.mp hpW
    obtain ⟨hml,hmh⟩ := mem_Ico.mp (mem_product.mp hpair).1
    obtain ⟨hnat,htop⟩ := mem_Ioc.mp hwindow
    obtain ⟨hden,hnum,hcop,_⟩ := hlabel p hpW
    let a := (label p).num.natAbs
    let q := (label p).den
    have hdq : 0 < q := (label p).den_pos
    have he := (hloc p hpW).2.2.2.2
    change Nat.dist (q*p.2) (a*p.1) ≤ B at he
    rw [Nat.dist] at he
    obtain ⟨h₁,h₂⟩ := slope_rectangle (m:=(p.1:ℝ)) (n:=(p.2:ℝ)) (a:=(a:ℝ)) (q:=(q:ℝ)) (H:=(H:ℝ)) hx hm hqr (by exact_mod_cast hdq : 1 ≤ (q:ℝ)) hM2 (by exact_mod_cast hml)
      (by exact_mod_cast hmh.le) (by exact_mod_cast hnat.le) (by exact_mod_cast htop.trans (Nat.add_le_add_left ht X))
      (Nat.cast_le.mpr hHX) hBL (by exact_mod_cast (show q*p.2 ≤ a*p.1+B by omega)) (by exact_mod_cast (show a*p.1 ≤ q*p.2+B by omega))
    have hpos : 0 < (a:ℝ) := (by positivity : 0 < (q:ℝ)*X/(8*(M:ℝ)^2)).trans_le h₁
    have hupper := h₂.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hden : (q:ℝ) ≤ Q) (by norm_num : (0:ℝ) ≤ 3)) hx.le) (sq_nonneg _)).trans hU)
    exact ⟨hnum,by exact_mod_cast hpos,by exact_mod_cast hupper,hden,hcop,hw',h₁,h₂⟩
  have hsub : D.image rationalKey ⊆ J := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    obtain ⟨_,ha,ha',hq,_,_⟩ := hdir v hv
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨ha,by change v.num.natAbs < 1+U; omega⟩,mem_Ico.mpr ⟨v.den_pos,by change v.den < 1+Q; omega⟩⟩
  have hinj := ratkey_injective (D:=D) (fun v hv => (hdir v hv).1)
  have hDc : (D.card:ℝ) ≤ (U:ℝ)*Q := by
    have h := card_le_card hsub
    rw [card_image_of_injOn hinj,card_product,Nat.card_Ico,Nat.card_Ico,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  let row := fun v => A.filter (fun p => label p=v)
  have pick (v : ℚ) : ∃ m n t : ℕ, v∈D → (t:ℝ) ≤ P^3*L ∧
      ‖∑ p∈row v,f p‖ ≤ (P^3*L)*‖∑ k∈range t,w^(((m:ℤ)+(k:ℤ)*v.den)*((n:ℤ)-(k:ℤ)*v.num.natAbs))‖ := by
    by_cases h : v∈D
    · obtain ⟨_,ha,_,hq,hcop,hwide,hlo,hup⟩ := hdir v h
      have hqa := v.den_pos
      have ha' : 0 < (v.num.natAbs:ℝ) := by exact_mod_cast ha
      have hq' : 0 < (v.den:ℝ) := by exact_mod_cast hqa
      let R := W.filter (fun p => label p=v)
      have hr : row v=R := by
        ext p
        simp only [row,R,A,mem_filter]
        constructor
        · rintro ⟨⟨h,_⟩,e⟩; exact ⟨h,e⟩
        · rintro ⟨h,e⟩; exact ⟨⟨h,e ▸ hwide⟩,e⟩
      have hne : R.Nonempty := by
        obtain ⟨p,hp,he⟩ := mem_image.mp h
        exact ⟨p,mem_filter.mpr ⟨(mem_filter.mp hp).1,he⟩⟩
      have hdata (p : ℕ×ℕ) (hp : p∈R) : Nat.dist (v.den*p.2) (v.num.natAbs*p.1) ≤ B ∧ p.1 ≤ 3*G ∧ p.2 ≤ 3*G := by
        obtain ⟨hs,he⟩ := mem_filter.mp hp
        obtain ⟨_,h₁,_,h₂,hd⟩ := hloc p hs
        rw [he] at hd
        exact ⟨hd,h₁,h₂⟩
      obtain ⟨m,n,u,hu,hhit⟩ := tangent_row_witness hX hM ha hqa hcop hG label horder v Z j i i' b b' hi hi' w hne hdata
      obtain ⟨hC,hD⟩ := line_scale_budget hx hh hm (by exact_mod_cast hq0) hq' ha' (Nat.cast_nonneg B) hBL hV (Nat.cast_le.mpr hq)
        hwide hlo hup hbal (hL ▸ hpr.trans hLL)
      have hlen : (u:ℝ) ≤ P^3*L := calc
        _ ≤ ((B/(v.num.natAbs*v.den)+1:ℕ):ℝ) := Nat.cast_le.mpr hu
        _ ≤ 1+(B:ℝ)/((v.num.natAbs:ℝ)*v.den) := by
          push_cast
          have he := Nat.cast_div_le (α:=ℝ) (m:=B) (n:=v.num.natAbs*v.den)
          push_cast at he; linarith only [he]
        _ ≤ 8192*V^2*L := hL ▸ hD
        _ ≤ P^3*L := mul_le_mul_of_nonneg_right ((mul_le_mul (by linarith : (8192:ℝ) ≤ P) (pow_le_pow_left₀ (by linarith) hVP 2) (sq_nonneg _) hp.le).trans_eq (by ring)) hl.le
      refine ⟨m,n,u,fun _ => ⟨hlen,?_⟩⟩
      rw [hr]
      apply hhit.trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hCt : 1+(2*(M:ℝ))*(4*(v.num.natAbs:ℝ)*v.den*t+(B:ℝ)^2)/((v.den:ℝ)*X) ≤ 4096*V*L := by
        apply le_trans _ (hL ▸ hC)
        gcongr
      calc _ ≤ (4096*V*L)*P := mul_le_mul hCt hweight (by positivity) (by positivity)
           _ ≤ (P*P*L)*P := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hVP (by linarith) hp.le) hl.le) hp.le
           _ = _ := by ring
    · exact ⟨0,0,0,fun he => (h he).elim⟩
  choose m n t' hpick using pick
  let g := fun v : ℚ => ‖∑ k∈range (t' v),w^((((m v:ℕ):ℤ)+(k:ℤ)*v.den)*(((n v:ℕ):ℤ)-(k:ℤ)*v.num.natAbs))‖
  have hgc (v : ℚ) (hv : v∈D) : g v ≤ P^3*L := by
    have hunit (s : ℤ) : ‖w^s‖=1 := by rw [norm_zpow,hw,one_zpow]
    apply (norm_sum_le ..).trans
    simpa only [hunit,sum_const,card_range,nsmul_eq_mul,mul_one] using (hpick v hv).1
  have htotal : ‖∑ p∈A,f p‖ ≤ (P^3*L)*(∑ v∈D,g v) := by
    have he : (∑ v∈D,∑ p∈row v,f p)=∑ p∈A,f p := sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem label hp) f
    rw [←he,mul_sum]
    exact (norm_sum_le ..).trans (sum_le_sum (fun v hv => (hpick v hv).2))
  constructor
  · apply htotal.trans
    calc _ ≤ (P^3*L)*((D.card:ℝ)*(P^3*L)) := mul_le_mul_of_nonneg_left ((sum_le_sum hgc).trans_eq (by rw [sum_const,nsmul_eq_mul])) (by positivity)
         _ ≤ (P^3*L)*(((U:ℝ)*Q)*(P^3*L)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDc (by positivity)) (by positivity)
         _ = P^6*((U:ℝ)*Q*L^2) := by ring
         _ ≤ P^6*(P*H) := mul_le_mul_of_nonneg_left hslots (pow_nonneg hp.le _)
         _ = _ := by ring
  intro hbig
  let F := D.filter (fun v => L/P^7 ≤ g v)
  have hrich := rich_directions D g (by linarith : 4 ≤ P) hl (mul_nonneg (Nat.cast_nonneg U) (Nat.cast_nonneg Q)) hDc hslots hgc (hbig.trans htotal)
  let T := F.image (fun v => (v.den,v.num.natAbs))
  have hFi : Set.InjOn (fun v : ℚ => (v.den,v.num.natAbs)) (↑F:Set ℚ) := by
    intro v hv u hu he
    apply hinj (mem_filter.mp hv).1 (mem_filter.mp hu).1
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  have hT : T ⊆ Ico 1 (1+Q) ×ˢ Ico 1 (1+U) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    have hmem := mem_product.mp (hsub (mem_image_of_mem rationalKey (mem_filter.mp hv).1))
    exact mem_product.mpr ⟨hmem.2,hmem.1⟩
  apply dense_tangent_period hq0 hUpos hH hP hLL hQL hUL (by simpa only [mul_comm (Q:ℝ) (U:ℝ)] using hcapacity) T hT (by
    rw [show T.card=F.card from card_image_of_injOn hFi,mul_comm (Q:ℝ) (U:ℝ)]; exact hrich) hw
  intro p hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  exact ⟨m v,n v,t' v,(hpick v (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩

/-- Rounding the fourth-root tangent denominator preserves the capacity of the direction rectangle. -/
private theorem tangent_parameters {Y T : ℝ} (hY : 0 < Y) (hT : 0 < T)
    {x H M : ℕ} (hx : 0 < x) (hH : 0 < H) (hM : 0 < M)
    (hxl : Y/2 ≤ x) (hxu : (x:ℝ) ≤ 2*Y) (hHl : T ≤ H) (hHu : (H:ℝ) ≤ 2*T)
    (hM2 : (M:ℝ)^2 ≤ 16*x) (hfit : (M:ℝ)^2 ≤ Y*T) (hraw : 2 ≤ (M:ℝ)/(Y*T)^(1/4:ℝ)) :
    let R := (Y*T)^(1/4:ℝ)
    let Q := ⌊(M:ℝ)/R⌋₊
    let U := ⌈3*(Q:ℝ)*x/(M:ℝ)^2⌉₊
    let L := (H:ℝ)*Q/M
    0 < Q ∧ (M:ℝ)/(2*R) ≤ Q ∧ Q^2 ≤ M ∧ (M:ℝ)^4 ≤ 256*(x:ℝ)*H*(Q:ℝ)^4 ∧
    (Q:ℝ)/16 ≤ U ∧ T/(2*R) ≤ L ∧
    (U:ℝ)*Q*L^2 ≤ 80*H ∧ (H:ℝ) ≤ 32*((U:ℝ)*Q*L^2) := by
  let R := (Y*T)^(1/4:ℝ)
  let Q := ⌊(M:ℝ)/R⌋₊
  let U := ⌈3*(Q:ℝ)*x/(M:ℝ)^2⌉₊
  let L := (H:ℝ)*Q/M
  have hxp : 0 < (x:ℝ) := by exact_mod_cast hx
  have hhp : 0 < (H:ℝ) := by exact_mod_cast hH
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hr : 0 < R := Real.rpow_pos_of_pos (mul_pos hY hT) _
  have hfour : R^4=Y*T := by dsimp only [R]; rw [←Real.rpow_natCast,←Real.rpow_mul (mul_nonneg hY.le hT.le)]; norm_num
  have hqu : (Q:ℝ) ≤ (M:ℝ)/R := Nat.floor_le (div_nonneg hm.le hr.le)
  have hfloor := Nat.lt_floor_add_one ((M:ℝ)/R)
  change (M:ℝ)/R < (Q:ℝ)+1 at hfloor
  change 2 ≤ (M:ℝ)/R at hraw
  have hql : (M:ℝ)/(2*R) ≤ Q := by
    rw [show (M:ℝ)/(2*R)=(M/R)/2 by ring]
    linarith only [hfloor,hraw]
  have hqp := (div_pos hm (mul_pos (by norm_num) hr)).trans_le hql
  have hq : 0 < Q := by exact_mod_cast hqp
  have hq1 : 1 ≤ (Q:ℝ) := by exact_mod_cast hq
  have hsq : (Q:ℝ)^2 ≤ M := by
    have hmr : (M:ℝ) ≤ R^2 := by
      apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) (sq_nonneg R)
      simpa only [←pow_mul,show 2*2=4 by decide,hfour] using hfit
    apply (pow_le_pow_left₀ hqp.le hqu 2).trans
    rw [div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos hr)).mpr (by rw [sq (M:ℝ)]; exact mul_le_mul_of_nonneg_left hmr hm.le)
  have hYt : Y*T ≤ 2*((x:ℝ)*H) := calc
    _ ≤ (2*(x:ℝ))*(H:ℝ) := mul_le_mul (by linarith) hHl hT.le (by positivity)
    _ = _ := by ring
  have hyt : (x:ℝ)*H ≤ 4*(Y*T) := (mul_le_mul hxu hHu hhp.le (by positivity)).trans_eq (by ring)
  have hscale : (M:ℝ)^4 ≤ 32*((x:ℝ)*H*(Q:ℝ)^4) := calc
    _ ≤ ((Q:ℝ)*(2*R))^4 := pow_le_pow_left₀ hm.le ((div_le_iff₀ (mul_pos (by norm_num) hr)).mp hql) 4
    _ = 16*R^4*(Q:ℝ)^4 := by ring
    _ ≤ _ := by rw [hfour]; linarith only [mul_le_mul_of_nonneg_right hYt (pow_nonneg hqp.le 4)]
  have hupper : (x:ℝ)*H*(Q:ℝ)^4 ≤ 4*(M:ℝ)^4 := calc
    _ ≤ (4*(Y*T))*((M:ℝ)/R)^4 := mul_le_mul hyt (pow_le_pow_left₀ hqp.le hqu 4) (pow_nonneg hqp.le _) (by positivity)
    _ = _ := by rw [←hfour]; field_simp
  let Z := (Q:ℝ)*x/(M:ℝ)^2
  have hz : 0 < Z := by dsimp only [Z]; positivity
  have hZ : 1 ≤ 16*Z := by
    have h := hM2.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hxp.le hq1) (by norm_num : (0:ℝ) ≤ 16))
    change 1 ≤ 16*((Q:ℝ)*x/(M:ℝ)^2)
    rw [←mul_div_assoc]; exact (one_le_div (sq_pos_of_pos hm)).mpr h
  have hUlo : 3*Z ≤ U := (le_of_eq (by dsimp only [Z]; ring)).trans (Nat.le_ceil (3*(Q:ℝ)*x/(M:ℝ)^2))
  have hUhi : (U:ℝ) ≤ 20*Z := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*(Q:ℝ)*x/(M:ℝ)^2)
    have he : 3*(Q:ℝ)*x/(M:ℝ)^2=3*Z := by dsimp only [Z]; ring
    change (U:ℝ) < _ at h; rw [he] at h
    linarith only [h,hZ,le_of_lt hz]
  have hQty : (Q:ℝ)/16 ≤ U := by
    apply le_trans _ hUlo
    dsimp only [Z]
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ) < 16) (sq_pos_of_pos hm)).mpr
    linarith only [mul_le_mul_of_nonneg_left hM2 hqp.le,mul_nonneg hqp.le hxp.le]
  have hLc : T/(2*R) ≤ L := calc
    _ = T*((M:ℝ)/(2*R))/M := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul hHl hql (by positivity) hhp.le) hm.le
  have hcap : (U:ℝ)*Q*L^2 ≤ 80*H := calc
    _ ≤ (20*Z)*Q*L^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUhi hqp.le) (sq_nonneg L)
    _ = (20*(H:ℝ)/(M:ℝ)^4)*((x:ℝ)*H*(Q:ℝ)^4) := by dsimp only [L,Z]; ring
    _ ≤ (20*(H:ℝ)/(M:ℝ)^4)*(4*(M:ℝ)^4) := mul_le_mul_of_nonneg_left hupper (by positivity)
    _ = _ := by field_simp; norm_num
  have hfloor' : (H:ℝ) ≤ 32*((U:ℝ)*Q*L^2) := calc
    _ ≤ (H:ℝ)/(M:ℝ)^4*(32*((x:ℝ)*H*(Q:ℝ)^4)) := by
       have h := mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (H:ℝ)/(M:ℝ)^4)
       exact (le_of_eq (by field_simp : (H:ℝ)=H/(M:ℝ)^4*(M:ℝ)^4)).trans h
    _ = 32*(Z*Q*L^2) := by dsimp only [Z,L]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hUlo,hz] : Z ≤ U) hqp.le) (sq_nonneg L)) (by norm_num)
  exact ⟨hq,hql,by exact_mod_cast hsq,(hscale.trans (by linarith only [mul_nonneg (mul_nonneg hxp.le hhp.le) (pow_nonneg hqp.le 4)])),hQty,hLc,hcap,hfloor'⟩

private theorem near_from_return {X H q b j : ℕ} (hq : 0 < q) {z : ℂ} (hz : ‖z‖=1)
    (hqcap : (q:ℝ) ≤ (Real.log X)^b) (hret : 2*(H:ℝ)*‖z^q-1‖ ≤ (Real.log X)^j) : MinorArcs.nearRational X H b j z := by
  have hunit : ‖z^q‖=1 := by rw [norm_pow,hz,one_pow]
  obtain ⟨v,hv,hvq,hnear⟩ := MinorArcs.Spectrum.small_root hunit hq
  have hv0 : v≠0 := by intro he; simp [he] at hv
  let w := z/v
  have hw : ‖w‖=1 := by dsimp only [w]; rw [norm_div,hz,hv,div_one]
  have hwq : w^q=1 := by dsimp only [w]; rw [div_pow,hvq,div_self (by intro he; simp [he] at hunit)]
  have he : ‖z-w‖=‖v-1‖ := by
    have h : z-w=(z/v)*(v-1) := by dsimp only [w]; field_simp
    rw [h,norm_mul,show ‖z/v‖=1 from hw,one_mul]
  refine ⟨q,hq,hqcap,w,hw,hwq,?_⟩
  rw [he]
  have hc := (le_mul_of_one_le_left (norm_nonneg (v-1)) (by exact_mod_cast hq : 1 ≤ (q:ℝ))).trans hnear
  exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg H)).trans ((by ring : (H:ℝ)*(2*‖z^q-1‖)=2*H*‖z^q-1‖).le.trans hret)

/-- A dense set of comparable outer factors with short periods for their powered phases gives a short period of the original phase. -/
theorem cofactor_periods (a b s : ℕ) : ∃ K : ℕ, ∀ᶠ X : ℕ in Filter.atTop, ∀ H D N : ℕ,
    (X:ℝ)^(17/36:ℝ) ≤ H → 0 < D → (D:ℝ) ≤ (X:ℝ)^(1/40:ℝ) → (N:ℝ) ≤ (Real.log X)^s*D →
    ∀ S ⊆ Ico D N, (D:ℝ)/(Real.log X)^a ≤ S.card → ∀ z : ℂ, ‖z‖=1 →
    (∀ d∈S, ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (Real.log X)^b ∧ ‖(z^d)^q-1‖ ≤ (Real.log X)^b*D/H) →
    MinorArcs.nearRational X H K K z := by
  let u := a+b+s+1
  let r := 5*u
  let K := b+r+1
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  refine ⟨K,?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 100000,
    hn.eventually (ThinBoundary.eventual_log_power (r+b) (1/4) 2 (by norm_num)),Filter.eventually_ge_atTop (2:ℕ)]
    with X hlog hsave hX
  intro H D N hHlo hD hDcap hN S hS hSc z hz hret
  let l := Real.log (X:ℝ)
  let δ := 1/l^u
  let ε := l^b*D/H
  change 100000 ≤ l at hlog
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx : 0 < (X:ℝ) := by linarith
  have hh := (Real.rpow_pos_of_pos hx _).trans_le hHlo
  have hdn : 0 < (D:ℝ) := by exact_mod_cast hD
  have hne : S.Nonempty := card_pos.mp (by exact_mod_cast (div_pos hdn (pow_pos hlp a)).trans_le hSc)
  let I := Icc 1 ⌊l^b⌋₊
  let close := fun d q : ℕ => ‖(z^d)^q-1‖ ≤ ε
  obtain ⟨q,hq,F,hF,hcard,hper⟩ := ShortPrimeWindows.common_choice S I hne close (fun d hd => by
    obtain ⟨q,hq,hcap,he⟩ := hret d hd; exact ⟨q,mem_Icc.mpr ⟨hq,Nat.le_floor hcap⟩,he⟩)
  have hqp := (mem_Icc.mp hq).1
  have hIq : (I.card:ℝ) ≤ l^b := by simpa only [I,Nat.card_Icc,Nat.add_sub_cancel] using Nat.floor_le (pow_nonneg hlp.le b)
  have hqcap := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le (pow_nonneg hlp.le b))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ ≤ 1 := (div_le_one (pow_pos hlp _)).mpr (one_le_pow₀ hl1)
  let R := MinorArcs.Spectrum.recurrenceSize δ
  have hrpos : 78337 ≤ l^u := by
    have he := pow_le_pow_right₀ hl1 (by dsimp only [u]; omega : 1 ≤ u)
    rw [pow_one] at he; linarith
  have hR : (R:ℝ) ≤ l^r := (MinorArcs.Spectrum.recurrence_size_upper hrpos).trans_eq (by dsimp only [r]; rw [Nat.mul_comm 5 u,pow_mul])
  have hη : 4896*(1/(δ/2))^4 < (R:ℝ) := by
    simp only [R,MinorArcs.Spectrum.recurrenceSize,Nat.cast_add,Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hsmall : (R:ℝ)*ε ≤ 1/2 := by
    have hbudget : 2*l^(r+b)*(D:ℝ) ≤ H := calc
      _ ≤ (X:ℝ)^(1/4:ℝ)*(X:ℝ)^(1/40:ℝ) := mul_le_mul hsave hDcap hdn.le (by positivity)
      _ = (X:ℝ)^((1/4:ℝ)+1/40) := (Real.rpow_add hx ..).symm
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/4:ℝ)+1/40 ≤ 17/36)).trans hHlo
    calc _ ≤ l^r*ε := mul_le_mul_of_nonneg_right hR (by dsimp only [ε]; positivity)
         _ = (l^(r+b)*D)/(H:ℝ) := by dsimp only [ε]; rw [pow_add]; ring
         _ ≤ _ := (div_le_iff₀ hh).mpr (by linarith only [hbudget])
  have hFn : 0 < N := by
    obtain ⟨m,hm⟩ := hne
    exact (Nat.zero_le _).trans_lt (mem_Ico.mp (hS hm)).2
  have hmass : δ*(N:ℝ) ≤ F.card := by
    have hc : (S.card:ℝ) ≤ (I.card:ℝ)*F.card := by exact_mod_cast hcard
    have hd := (div_le_iff₀ (pow_pos hlp _)).mp (hSc.trans (hc.trans (mul_le_mul_of_nonneg_right hIq (Nat.cast_nonneg F.card))))
    change 1/l^u*(N:ℝ) ≤ _
    rw [one_div,inv_mul_eq_div]
    apply (div_le_iff₀ (pow_pos hlp u)).mpr
    calc _ ≤ l^s*((l^b*F.card)*l^a) := hN.trans (mul_le_mul_of_nonneg_left hd (pow_nonneg hlp.le _))
         _ = (F.card:ℝ)*l^(a+b+s) := by rw [pow_add l (a+b) s,pow_add l a b]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by dsimp only [u]; omega)) (Nat.cast_nonneg _)
  have hu : ‖z^q‖=1 := by rw [norm_pow,hz,one_pow]
  obtain ⟨m,hm,hmR,hφ⟩ := MinorArcs.Spectrum.rotation_recurrence hD hFn F (hF.trans hS) hδ hδ1 hmass hη hsmall hu (fun d hd => by
    have h := hper d hd
    change ‖(z^d)^q-1‖ ≤ ε at h
    rwa [←pow_mul,Nat.mul_comm d q,pow_mul] at h)
  have hmc := (Nat.cast_le.mpr hmR.le).trans hR
  have hq' : ((q*m:ℕ):ℝ) ≤ l^K := calc
    _ ≤ l^b*l^r := by rw [Nat.cast_mul]; exact mul_le_mul hqcap hmc (Nat.cast_nonneg m) (pow_nonneg hlp.le _)
    _ = l^(b+r) := (pow_add ..).symm
    _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [K]; omega)
  apply near_from_return (H:=H) (Nat.mul_pos hqp hm) hz hq'
  rw [pow_mul]
  have hcast := mul_le_mul_of_nonneg_left hφ (show 0 ≤ 2*(H:ℝ) by positivity)
  apply hcast.trans
  calc _ = 4*m*l^b := by dsimp only [ε]; field_simp; ring
       _ ≤ 4*l^r*l^b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmc (by norm_num)) (pow_nonneg hlp.le _)
       _ ≤ l*l^r*l^b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlp.le _)) (pow_nonneg hlp.le _)
       _ = _ := by dsimp only [K]; rw [pow_succ,pow_add]; ring

private noncomputable def tangentDen (G H d M : ℕ) : ℕ :=
  ⌊(M:ℝ)/(((G:ℝ)/d)*((H:ℝ)/d))^(1/4:ℝ)⌋₊

private theorem division_gap (x : ℕ) {d : ℕ} (hd : 0 < d) : (x:ℝ)/d < ((x/d:ℕ):ℝ)+1 := by
  apply (div_lt_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ))).mpr
  have he := Nat.mod_add_div x d
  have hr := Nat.mod_lt x hd
  exact_mod_cast (show x < (x/d+1)*d by rw [Nat.add_mul,Nat.mul_comm (x/d) d,one_mul]; omega)

/-- The same denominator height works for all starts sharing the two factor scales and the outer cofactor. -/
private theorem physical_tangent_parameters (b p : ℕ) : ∀ᶠ G : ℕ in Filter.atTop, ∀ H d M : ℕ,
    (G:ℝ)^(17/36:ℝ) ≤ H → H ≤ G → RootScale b G H → 0 < d → (d:ℝ) ≤ (G:ℝ)^(1/40:ℝ) →
    (G:ℝ)^(5/12:ℝ) ≤ M → d*M^2 ≤ 6*G → ∀ x∈Ico G (2*G),
    let y := x/d
    let h := H/d+1
    let Q := tangentDen G H d M
    let U := ⌈3*(Q:ℝ)*y/(M:ℝ)^2⌉₊
    let L := (h:ℝ)*Q/M
    let P := (Real.log G)^p
    0 < y ∧ h ≤ y ∧ Q^2 ≤ M ∧ 128 ≤ Q ∧ (G:ℝ)^(1/100:ℝ) ≤ Q ∧ (M:ℝ)^2 ≤ 16*y ∧
    (M:ℝ)^4 ≤ 256*(y:ℝ)*h*(Q:ℝ)^4 ∧ P^10000 ≤ Q ∧ P^10000 ≤ U ∧ P^10000 ≤ L ∧
    (U:ℝ)*Q*L^2 ≤ 80*h ∧ (h:ℝ) ≤ 32*((U:ℝ)*Q*L^2) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hn.eventually (ThinBoundary.eventual_log_power b (1/100) 1 (by norm_num)),
    hn.eventually (ThinBoundary.eventual_log_power (p*10000) (1/100) 1 (by norm_num)),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp hn).eventually_ge_atTop 128,
    Filter.eventually_ge_atTop (2:ℕ)] with G hg hlog hpow hG
  intro H d M hlo hHG hr hd hdc hmc hmd x hx
  let Y := (G:ℝ)/d
  let T := (H:ℝ)/d
  let R := (Y*T)^(1/4:ℝ)
  let Q := tangentDen G H d M
  let h := H/d+1
  let y := x/d
  let U := ⌈3*(Q:ℝ)*y/(M:ℝ)^2⌉₊
  let L := (h:ℝ)*Q/M
  let P := (Real.log G)^p
  have hG1 : 1 ≤ (G:ℝ) := by exact_mod_cast (show 1 ≤ G by omega)
  have hGp : 0 < (G:ℝ) := by linarith
  have hdr : 0 < (d:ℝ) := by exact_mod_cast hd
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hhr := (Real.rpow_pos_of_pos hGp _).trans_le hlo
  have hmr := (Real.rpow_pos_of_pos hGp _).trans_le hmc
  have hmp : 0 < M := by exact_mod_cast hmr
  have hTp : 0 < T := div_pos hhr hdr
  have hYp : 0 < Y := div_pos hGp hdr
  have hRp : 0 < R := Real.rpow_pos_of_pos (mul_pos hYp hTp) _
  change 128 ≤ (G:ℝ)^(1/100:ℝ) at hpow
  have hcmp {s t : ℝ} (hst : s ≤ t) : (G:ℝ)^s ≤ (G:ℝ)^t := Real.rpow_le_rpow_of_exponent_le hG1 hst
  have hHhi : (H:ℝ) ≤ (G:ℝ)^(51/100:ℝ) := hr.2.trans (calc
    _ ≤ Real.sqrt G*(G:ℝ)^(1/100:ℝ) := mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hg) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_eq_rpow,←Real.rpow_add hGp]; norm_num)
  have hTlow : (G:ℝ)^(11/25:ℝ) ≤ T := (le_div_iff₀ hdr).mpr (calc
    _ ≤ (G:ℝ)^(11/25:ℝ)*(G:ℝ)^(1/40:ℝ) := mul_le_mul_of_nonneg_left hdc (by positivity)
    _ = (G:ℝ)^((11/25:ℝ)+1/40) := (Real.rpow_add hGp ..).symm
    _ ≤ _ := (hcmp (by norm_num : (11/25:ℝ)+1/40 ≤ 17/36)).trans hlo)
  have hT128 : 128 ≤ T := hpow.trans ((hcmp (by norm_num : (1/100:ℝ) ≤ 11/25)).trans hTlow)
  have hTY : T ≤ Y := div_le_div_of_nonneg_right (Nat.cast_le.mpr hHG) hdr.le
  have hRcap : R ≤ (G:ℝ)^(19/50:ℝ) := calc
    _ ≤ ((G:ℝ)*(G:ℝ)^(51/100:ℝ))^(1/4:ℝ) := Real.rpow_le_rpow (mul_nonneg hYp.le hTp.le) (mul_le_mul (div_le_self hGp.le hd1)
        ((div_le_self hhr.le hd1).trans hHhi) hTp.le hGp.le) (by norm_num)
    _ = (G:ℝ)^(((1:ℝ)+51/100)*(1/4)) := by rw [Real.rpow_mul hGp.le,Real.rpow_add hGp,Real.rpow_one]
    _ ≤ _ := hcmp (by norm_num)
  have hraw : 2*(G:ℝ)^(1/50:ℝ) ≤ (M:ℝ)/R := (le_div_iff₀ hRp).mpr (calc
    _ ≤ ((G:ℝ)^(1/100:ℝ)*(G:ℝ)^(1/50:ℝ))*(G:ℝ)^(19/50:ℝ) := mul_le_mul
        (mul_le_mul_of_nonneg_right (by linarith only [hpow] : 2 ≤ (G:ℝ)^(1/100:ℝ)) (by positivity)) hRcap hRp.le (by positivity)
    _ = (G:ℝ)^((1/100:ℝ)+1/50+19/50) := by rw [Real.rpow_add hGp,Real.rpow_add hGp]
    _ ≤ _ := (hcmp (by norm_num : (1/100:ℝ)+1/50+19/50 ≤ 5/12)).trans hmc)
  have hlogP : P^10000 ≤ (G:ℝ)^(1/100:ℝ) := by simpa only [P,←pow_mul,one_mul] using hlog
  have hyu : (y:ℝ) ≤ 2*Y := (Nat.cast_div_le (α:=ℝ) (m:=x) (n:=d)).trans (calc
    _ ≤ (2*(G:ℝ))/d := div_le_div_of_nonneg_right (by exact_mod_cast (mem_Ico.mp hx).2.le) hdr.le
    _ = _ := by dsimp only [Y]; ring)
  have hyl : Y/2 ≤ (y:ℝ) := by
    have h := (div_le_div_of_nonneg_right (Nat.cast_le.mpr (mem_Ico.mp hx).1 : (G:ℝ) ≤ x) hdr.le).trans_lt (division_gap x hd)
    change Y < (y:ℝ)+1 at h
    linarith only [h,hTY,hT128]
  have hyl' : 0 < y := by exact_mod_cast (div_pos hYp (by norm_num : (0:ℝ) < 2)).trans_le hyl
  have hHu : (h:ℝ) ≤ 2*T := by
    dsimp only [h]; push_cast
    have h := Nat.cast_div_le (α:=ℝ) (m:=H) (n:=d)
    change _ ≤ T at h; linarith only [h,hT128]
  have hHl : T ≤ (h:ℝ) := by simpa only [h,Nat.cast_add,Nat.cast_one] using (division_gap H hd).le
  have hM2 : (M:ℝ)^2 ≤ 6*Y := by
    change _ ≤ 6*((G:ℝ)/d)
    rw [←mul_div_assoc]; apply (le_div_iff₀ hdr).mpr
    have he : (d:ℝ)*(M:ℝ)^2 ≤ 6*G := by exact_mod_cast hmd
    linarith only [he]
  have hM2x : (M:ℝ)^2 ≤ 16*y := by linarith only [hM2,hyl,hYp]
  have hfit : (M:ℝ)^2 ≤ Y*T := hM2.trans (by linarith only [mul_le_mul_of_nonneg_left (show 6 ≤ T by linarith) hYp.le])
  have h₂ : 2 ≤ (M:ℝ)/R := (by linarith only [Real.one_le_rpow hG1 (by norm_num : (0:ℝ) ≤ 1/50)] : 2 ≤ 2*(G:ℝ)^(1/50:ℝ)).trans hraw
  obtain ⟨hqp,hqlo,hqs,hbal,hUlo,hLlo,hcap,hcap'⟩ := tangent_parameters hYp hTp hyl' (Nat.succ_pos _) hmp hyl hyu hHl hHu hM2x hfit h₂
  have hQlo : (G:ℝ)^(1/50:ℝ) ≤ Q := by
    change M/(2*R) ≤ (Q:ℝ) at hqlo
    rw [show (M:ℝ)/(2*R)=(M/R)/2 by ring] at hqlo
    linarith only [hqlo,hraw]
  have hUbig : (G:ℝ)^(1/100:ℝ) ≤ U := by
    apply le_trans _ hUlo
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 16)).mpr
    calc _ ≤ (G:ℝ)^(1/100:ℝ)*(G:ℝ)^(1/100:ℝ) := mul_le_mul_of_nonneg_left (by linarith only [hpow]) (by positivity)
         _ = (G:ℝ)^(1/50:ℝ) := by rw [←Real.rpow_add hGp]; norm_num
         _ ≤ _ := hQlo
  have hLbig : (G:ℝ)^(1/100:ℝ) ≤ L := by
    apply le_trans _ hLlo
    apply (le_div_iff₀ (mul_pos (by norm_num) hRp)).mpr
    calc _ ≤ (G:ℝ)^(1/100:ℝ)*((G:ℝ)^(1/100:ℝ)*(G:ℝ)^(19/50:ℝ)) := mul_le_mul_of_nonneg_left
              (mul_le_mul (by linarith only [hpow]) hRcap hRp.le (by positivity)) (by positivity)
         _ = (G:ℝ)^((1/100:ℝ)+(1/100+19/50)) := by rw [Real.rpow_add hGp,Real.rpow_add hGp]
         _ ≤ _ := (hcmp (by norm_num : (1/100:ℝ)+(1/100+19/50) ≤ 11/25)).trans hTlow
  have hYG : 4*(H:ℝ) ≤ G := calc
    _ ≤ (G:ℝ)^(1/100:ℝ)*(G:ℝ)^(51/100:ℝ) := mul_le_mul (by linarith only [hpow]) hHhi hhr.le (by positivity)
    _ = (G:ℝ)^((1/100:ℝ)+51/100) := (Real.rpow_add hGp ..).symm
    _ ≤ _ := by simpa only [Real.rpow_one] using hcmp (by norm_num : (1/100:ℝ)+51/100 ≤ 1)
  have hhy : h ≤ y := by
    have h : 4*T ≤ Y := by dsimp only [T,Y]; rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right hYG hdr.le
    exact_mod_cast hHu.trans (by linarith only [h,hyl] : 2*T ≤ (y:ℝ))
  have hQ' := (hcmp (by norm_num : (1/100:ℝ) ≤ 1/50)).trans hQlo
  exact ⟨hyl',hhy,hqs,by exact_mod_cast hpow.trans hQ',hQ',hM2x,hbal,hlogP.trans hQ',hlogP.trans hUbig,hlogP.trans hLbig,hcap,hcap'⟩

private theorem divided_as_region {M : ℕ} (hM : 0 < M) (α β : ℕ→ℂ) (x t : ℕ) (w : ℂ) :
    MinorArcs.Spectrum.dyadicConvolution α β M x t w=
      ∑ p∈ambient x t M, α p.1*β p.2*w^(p.1*p.2) := by
  unfold MinorArcs.Spectrum.dyadicConvolution ambient
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro a ha
  have ha' := hM.trans_le (mem_Ico.mp ha).1
  let J := Icc 1 ((x+t)/M)
  have he : J.filter (fun n => a*n∈Ioc x (x+t))=Ioc (x/a) ((x+t)/a) := by
    ext n
    simp only [J,mem_filter,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨_,hl,hu⟩
      exact ⟨(Nat.div_lt_iff_lt_mul ha').mpr (by rwa [Nat.mul_comm]),(Nat.le_div_iff_mul_le ha').mpr (by rwa [Nat.mul_comm])⟩
    · rintro ⟨hl,hu⟩
      exact ⟨⟨(Nat.zero_le (x/a)).trans_lt hl,hu.trans (Nat.div_le_div_left (mem_Ico.mp ha).1 hM)⟩,
        by simpa only [Nat.mul_comm n a] using (Nat.div_lt_iff_lt_mul ha').mp hl,
        by simpa only [Nat.mul_comm n a] using (Nat.le_div_iff_mul_le ha').mp hu⟩
  change α a*MinorArcs.Spectrum.dividedSum β 0 x t a w=∑ n∈J,if a*n∈Ioc x (x+t) then α a*β n*w^(a*n) else 0
  rw [←sum_filter,he,MinorArcs.Spectrum.dividedSum,Nat.zero_max,mul_sum]
  apply sum_congr rfl; intro n _; rw [pow_mul,mul_assoc]

private theorem smooth_regions (α β : ArithmeticFunction ℝ) {M : ℕ} (hm : 0 < M)
    (hs : ∀ n : ℕ,α n≠0 → M ≤ n ∧ n < 4*M) (y t : ℕ) (w : ℂ) :
    MinorArcs.intervalSum (α*β) y t w =
      (∑ p∈ambient y t M,(α p.1:ℂ)*(β p.2:ℂ)*w^(p.1*p.2))+
      (∑ p∈ambient y t (2*M),(α p.1:ℂ)*(β p.2:ℂ)*w^(p.1*p.2)) := by
  let f := fun a : ℕ => (α a:ℂ)*MinorArcs.Spectrum.dividedSum (fun n => (β n:ℂ)) 0 y t a w
  have hz (d : ℕ) (hd : 4*M < d) : α d=0 := by by_contra h; have := (hs _ h).2; omega
  have hsum : MinorArcs.intervalSum (α*β) y t w=∑ a∈Ioc 0 (4*M),f a := by
    rw [MinorArcs.window_convolution α β (4*M) y t w hz]
    apply sum_congr rfl; intro a ha
    exact congrArg (fun g => (α a:ℂ)*g) (MinorArcs.Spectrum.divided_reindex (fun n => (β n:ℂ)) (mem_Ioc.mp ha).1 y t w)
  have hsub : Ico M (4*M) ⊆ Ioc 0 (4*M) := fun a ha => mem_Ioc.mpr ⟨hm.trans_le (mem_Ico.mp ha).1,(mem_Ico.mp ha).2.le⟩
  have hcut : (∑ a∈Ico M (4*M),f a)=∑ a∈Ioc 0 (4*M),f a := sum_subset hsub (fun a _ hout => by
    have h : α a=0 := by by_contra ha; exact hout (mem_Ico.mpr (hs a ha))
    simp only [f,h,Complex.ofReal_zero,zero_mul])
  rw [hsum,←hcut,←divided_as_region hm (fun n => (α n:ℂ)) (fun n => (β n:ℂ)) y t w,
    ←divided_as_region (Nat.mul_pos (by decide : 0 < (2:ℕ)) hm) (fun n => (α n:ℂ)) (fun n => (β n:ℂ)) y t w]
  change (∑ a∈Ico M (4*M),f a)=(∑ a∈Ico M (2*M),f a)+∑ a∈Ico (2*M) (2*(2*M)),f a
  rw [show 2*(2*M)=4*M by ring,sum_Ico_consecutive f (by omega : M ≤ 2*M) (by omega : 2*M ≤ 4*M)]

private theorem scaled_window_convolution (α β : ArithmeticFunction ℝ) (S : Finset ℕ) (hS : ∀ n∈S,0 < n)
    (hs : ∀ n : ℕ, α n≠0 → n∈S) (x t : ℕ) (w : ℂ) :
    MinorArcs.intervalSum (α*β) x t w =
      ∑ d∈S,(α d:ℂ)*MinorArcs.intervalSum β (x/d) ((x+t)/d-x/d) (w^d) := by
  let D := S.sup id
  have hD (n : ℕ) (hn : n∈S) : n ≤ D := le_sup (f:=id) hn
  have hzero (n : ℕ) (hn : D < n) : α n=0 := by by_contra he; exact (not_le_of_gt hn) (hD n (hs n he))
  have hsub : S ⊆ Ioc 0 D := fun n hn => mem_Ioc.mpr ⟨hS n hn,hD n hn⟩
  rw [MinorArcs.window_convolution α β D x t w hzero]
  symm
  apply sum_subset_zero_on_sdiff hsub
  · intro d hd
    have hz : α d=0 := by by_contra he; exact (mem_sdiff.mp hd).2 (hs d he)
    rw [hz,Complex.ofReal_zero,zero_mul]
  · intro d hd
    have h := MinorArcs.Spectrum.divided_reindex (fun n => (β n:ℂ)) (hS d hd) x t w
    rw [h,MinorArcs.Spectrum.dividedSum,Nat.zero_max]
    dsimp only [MinorArcs.intervalSum]
    rw [Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right x t))]

private theorem divided_length (x t H : ℕ) {d : ℕ} (hd : 0 < d) (ht : t ≤ H) : (x+t)/d-x/d ≤ H/d+1 := by
  rw [Nat.add_div (a:=x) (b:=t) hd,Nat.add_assoc,Nat.add_sub_cancel_left]
  split
  · exact Nat.add_le_add_right (Nat.div_le_div_right ht) 1
  · rw [Nat.add_zero]; exact (Nat.div_le_div_right ht).trans (Nat.le_succ _)


private theorem product_in_window {x t d m n : ℕ} (hd : 0 < d) :
    m*n∈Ioc (x/d) ((x+t)/d) ↔ d*m*n∈Ioc x (x+t) := by
  simp only [mem_Ioc,Nat.div_lt_iff_lt_mul hd,Nat.le_div_iff_mul_le hd]
  rw [show m*n*d=d*m*n by ring]

private noncomputable def shallowCount (G H M N v d x : ℕ) : ℕ :=
  let Q := tangentDen G H d M
  ((smallDirectionPairs M N ⌊(Q:ℝ)/(Real.log G)^v⌋₊ Q).filter (fun p => d*p.1*p.2∈Ioc x (x+H))).card

private theorem shallow_family (A B b : ℕ) (C : ℝ) : ∀ᶠ G : ℕ in Filter.atTop, ∀ H M N D : ℕ,
    (G:ℝ)^(17/36:ℝ) ≤ H → H ≤ G → RootScale b G H → (G:ℝ)^(5/12:ℝ) ≤ M → M ≤ N → N ≤ G →
    (M:ℝ)*N*D ≤ C*G → ∀ S : Finset ℕ, (S.card:ℝ) ≤ (Real.log G)*D →
    (∀ d∈S,0 < d ∧ (d:ℝ) ≤ (G:ℝ)^(1/40:ℝ) ∧ d*M^2 ≤ 6*G) →
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ G/(Real.log G)^A ∧ ∀ x∈Ico G (2*G),x∉E →
      (∑ d∈S,(shallowCount G H M N (A+B+3+1) d x:ℝ)) ≤ H/(Real.log G)^B := by
  let e := A+B+3
  filter_upwards [short_direction_window_mass e (by norm_num : (0:ℝ) < 1/100),physical_tangent_parameters b 0,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 4 C),Filter.eventually_ge_atTop (2:ℕ)]
    with G hsh hgeo hlog hG
  intro H M N D hlo hHG hr hM hMN hNG hprod S hSc hS
  let l := Real.log (G:ℝ)
  have hl : 4 ≤ l := le_of_max_le_left hlog
  have hlC : C ≤ l := le_of_max_le_right hlog
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hgp : 0 < G := by omega
  have hx : 0 < (G:ℝ) := by exact_mod_cast hgp
  have hh := (Real.rpow_pos_of_pos hx _).trans_le hlo
  have hm : 0 < M := by exact_mod_cast (Real.rpow_pos_of_pos hx _).trans_le hM
  let I := Ico G (2*G)
  let mass := fun x => ∑ d∈S,(shallowCount G H M N (e+1) d x:ℝ)
  let E := I.filter (fun x => (H:ℝ)/l^B < mass x)
  have per (d : ℕ) (hd : d∈S) : (∑ x∈I,(shallowCount G H M N (e+1) d x:ℝ)) ≤ H*((M:ℝ)*N/l^e) := by
    obtain ⟨hdp,hdX,hfit⟩ := hS d hd
    have hg := hgeo H d M hlo hHG hr hdp hdX hM hfit G (mem_Ico.mpr ⟨le_rfl,by omega⟩)
    exact hsh M N (tangentDen G H d M) hm hMN hNG hg.2.2.2.2.1 hg.2.2.1 H d
  have htotal : (∑ x∈I,mass x) ≤ (H:ℝ)*G/l^(A+B) := calc
    _ = ∑ d∈S,∑ x∈I,(shallowCount G H M N (e+1) d x:ℝ) := sum_comm
    _ ≤ (S.card:ℝ)*(H*((M:ℝ)*N/l^e)) := (sum_le_sum per).trans_eq (by rw [sum_const,nsmul_eq_mul])
    _ ≤ (l*D)*(H*((M:ℝ)*N/l^e)) := mul_le_mul_of_nonneg_right hSc (by positivity)
    _ = (l*H/l^e)*((M:ℝ)*N*D) := by ring
    _ ≤ (l*H/l^e)*(l*G) := mul_le_mul_of_nonneg_left (hprod.trans (mul_le_mul_of_nonneg_right hlC hx.le)) (by positivity)
    _ = ((H:ℝ)*G/l^(A+B))/l := by dsimp only [e]; rw [pow_add l (A+B) 3]; field_simp
    _ ≤ _ := div_le_self (by positivity) hl1
  refine ⟨E,?_,fun x hx he => le_of_not_gt (fun h => he (mem_filter.mpr ⟨hx,h⟩))⟩
  apply le_of_mul_le_mul_right _ (div_pos hh (pow_pos hlp B))
  calc _ = ∑ _x∈E,(H:ℝ)/l^B := by rw [sum_const,nsmul_eq_mul]
       _ ≤ ∑ x∈E,mass x := sum_le_sum (fun x hx => (mem_filter.mp hx).2.le)
       _ ≤ ∑ x∈I,mass x := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sum_nonneg (fun d _ => Nat.cast_nonneg _))
       _ ≤ _ := htotal.trans_eq (by change (H:ℝ)*G/l^(A+B)=(G:ℝ)/l^A*(H/l^B); rw [pow_add]; ring)

private theorem single_slot_norm {G n : ℕ} (hG : 3 ≤ G) (hn : 0 < n) (hcap : n ≤ 3*G) (Z j i b : ℕ) :
    ‖(ShortAPBoxedHB.boxFactor Z j i b n:ℂ)‖ ≤ 3*Real.log G := by
  have h := ShortAPSmallConductorProduct.sampling_coeff Z j i b n hn
  rw [ShortAPSmoothedFactor.complexCoeffs_apply] at h
  exact h.trans (ShortPrimeWindows.log_degree_cap hG hcap _ (ShortAPSmoothedFactor.logDegree_le_one _))

private theorem narrow_rows {G H x t d M N Q v : ℕ} (hG : 3 ≤ G) (hx : x∈Ico G (2*G)) (ht : t ≤ H) (hHG : H ≤ G)
    (hd : 0 < d) (hm : 0 < M) (hQ : Q=tangentDen G H d M) (Z j i i' b b' : ℕ) (w : ℂ) (hw : ‖w‖=1)
    (hsupp : ∀ n : ℕ,ShortAPBoxedHB.boxFactor Z j i' b' n≠0 → n ≤ N) (label : ℕ×ℕ→ℚ) :
    let y := x/d
    let u := (x+t)/d-x/d
    let P := ambient y u M
    let U := P.filter (fun p => (Q:ℝ) ≤ (Real.log G)^v*(label p).den)
    (∀ p∈P, (label p).den ≤ Q ∧ 0 ≤ (label p).num ∧ (label p).num.natAbs.Coprime (label p).den ∧
      Nat.dist ((label p).den*p.2) ((label p).num.natAbs*p.1) ≤ p.1/Q) →
    ‖∑ p∈P \ U,pairWeight Z j i i' b b' w p‖ ≤ (9*(Real.log G)^2)*(shallowCount G H M N v d x:ℝ) := by
  let l := Real.log (G:ℝ)
  let P := ambient (x/d) ((x+t)/d-x/d) M
  let U := P.filter (fun p => (Q:ℝ) ≤ l^v*(label p).den)
  let R := (P \ U).filter (fun p => ShortAPBoxedHB.boxFactor Z j i' b' p.2≠0)
  let W := fun p => pairWeight Z j i i' b b' w p
  dsimp only
  intro hdir
  have hl : 0 < l := Real.log_pos (by exact_mod_cast (show 1 < G by omega))
  have he : (∑ p∈P \ U,W p)=∑ p∈R,W p := Eq.symm (sum_subset (filter_subset ..) (fun p hp hn => by
    have hz : ShortAPBoxedHB.boxFactor Z j i' b' p.2=0 := not_ne_iff.mp (fun h => hn (mem_filter.mpr ⟨hp,h⟩))
    simp only [W,pairWeight,hz,Complex.ofReal_zero,mul_zero,zero_mul]))
  have endpoint := Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right x t) (c:=d))
  have hraw (p : ℕ×ℕ) (hp : p∈R) : p.1∈Ico M (2*M) ∧ p.2∈Icc 1 N ∧ d*p.1*p.2∈Ioc x (x+t) ∧
      ∃ q∈Ioc 0 ⌊(Q:ℝ)/l^v⌋₊,p.2∈closeAt p.1 q Q N := by
    obtain ⟨hs,hne⟩ := mem_filter.mp hp
    obtain ⟨hP,hU⟩ := mem_sdiff.mp hs
    obtain ⟨hp',hprod⟩ := mem_filter.mp hP
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp'
    have hn : p.2∈Icc 1 N := mem_Icc.mpr ⟨(mem_Icc.mp h₂).1,hsupp _ hne⟩
    rw [endpoint] at hprod
    have hlow : (l^v)*((label p).den:ℝ) < Q := lt_of_not_ge (fun h => hU (mem_filter.mpr ⟨hP,h⟩))
    have hcap : (label p).den ≤ ⌊(Q:ℝ)/l^v⌋₊ := Nat.le_floor ((le_div_iff₀ (pow_pos hl _)).mpr (by linarith only [hlow]))
    have herr := (hdir p hP).2.2.2
    rw [Nat.dist] at herr
    exact ⟨h₁,hn,(product_in_window hd).mp hprod,(label p).den,mem_Ioc.mpr ⟨(label p).den_pos,hcap⟩,
      mem_filter.mpr ⟨hn,(label p).num.natAbs,by omega,by omega⟩⟩
  have hcard : R.card ≤ shallowCount G H M N v d x := by
    apply card_le_card
    intro p hp
    obtain ⟨h₁,h₂,hwin,hq⟩ := hraw p hp
    simp only [smallDirectionPairs,mem_filter,mem_product]
    exact ⟨⟨⟨h₁,h₂⟩,by simpa only [hQ] using hq⟩,mem_Ioc.mpr ⟨(mem_Ioc.mp hwin).1,(mem_Ioc.mp hwin).2.trans (Nat.add_le_add_left ht x)⟩⟩
  rw [he]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _p∈R,9*l^2 := sum_le_sum (fun p hp => by
          obtain ⟨h₁,h₂,hwin,_⟩ := hraw p hp
          have hmp := hm.trans_le (mem_Ico.mp h₁).1
          have hnp := (mem_Icc.mp h₂).1
          have hprod : p.1*p.2 ≤ 3*G := by
            have he := (Nat.le_mul_of_pos_left (p.1*p.2) hd).trans_eq (by ring : d*(p.1*p.2)=d*p.1*p.2)
            have hh := (mem_Ioc.mp hwin).2; have hh' := (mem_Ico.mp hx).2; omega
          dsimp only [W,pairWeight]
          rw [norm_mul,norm_mul,norm_pow,hw,one_pow,mul_one]
          exact (mul_le_mul (single_slot_norm hG hmp ((Nat.le_mul_of_pos_right _ hnp).trans hprod) Z j i b)
            (single_slot_norm hG hnp ((Nat.le_mul_of_pos_left _ hmp).trans hprod) Z j i' b') (norm_nonneg _) (by positivity)).trans_eq (by change (3*l)*(3*l)=9*l^2; ring))
       _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_comm (9*l^2)]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

private theorem outer_mass_selection {A p u D H : ℕ} {l : ℝ} (hl : 8 ≤ l) (hD : 0 < D) (hH : 0 < H)
    (S : Finset ℕ) (g : ℕ→ℝ) (hS : (S.card:ℝ) ≤ l*D)
    (hcap : ∀ d∈S,g d ≤ 2*l^(7*u)*H/D) (hmass : (H:ℝ)/(2*l^A) ≤ l^p*(∑ d∈S,g d)) :
    let ρ := A+p+3
    let F := S.filter (fun d => (H:ℝ)/(D*l^ρ) ≤ g d)
    (D:ℝ)/l^(A+p+7*u+1) ≤ F.card := by
  let ρ := A+p+3
  let F := S.filter (fun d => (H:ℝ)/(D*l^ρ) ≤ g d)
  change (D:ℝ)/l^(A+p+7*u+1) ≤ F.card
  have hp : 0 < l := by linarith
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have hlarge : (∑ d∈F,g d) ≤ F.card*(2*l^(7*u)*H/D) :=
    (sum_le_sum (s:=F) (fun d hd => hcap d (mem_filter.mp hd).1)).trans_eq (by rw [sum_const,nsmul_eq_mul])
  have hsmall : (∑ d∈S \ F,g d) ≤ (l*D)*((H:ℝ)/(D*l^ρ)) := calc
    _ ≤ ∑ _d∈S \ F,(H:ℝ)/(D*l^ρ) := sum_le_sum (fun d hd => (lt_of_not_ge (fun he => (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨(mem_sdiff.mp hd).1,he⟩))).le)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hS) (by positivity)
  have he := sum_sdiff (f:=g) (show F ⊆ S from filter_subset ..)
  have hsum := hmass.trans (mul_le_mul_of_nonneg_left (show (∑ d∈S,g d) ≤ F.card*(2*l^(7*u)*H/D)+(l*D)*((H:ℝ)/(D*l^ρ)) by
    linarith only [he,hlarge,hsmall]) (pow_nonneg hp.le _))
  have hbudget : l^p*((l*D)*((H:ℝ)/(D*l^ρ))) ≤ (H:ℝ)/(4*l^A) := calc
    _ = (H:ℝ)/(l^2*l^A) := by dsimp only [ρ]; rw [pow_add l (A+p) 3,pow_add l A p]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left hh.le (by positivity) (mul_le_mul_of_nonneg_right (by nlinarith only [hl,sq_nonneg (l-1)] : 4 ≤ l^2) (pow_nonneg hp.le A))
  have hr : (H:ℝ)/(4*l^A) ≤ l^p*(F.card*(2*l^(7*u)*H/D)) := by
    linarith only [hsum,hbudget,show (H:ℝ)/(2*l^A)=H/(4*l^A)+H/(4*l^A) by ring]
  have hc := (div_le_iff₀ (by positivity : 0 < 4*l^A)).mp hr
  have h := mul_le_mul_of_nonneg_right hc hd.le
  have hid : (l^p*(F.card*(2*l^(7*u)*H/D))*(4*l^A))*D=(8*l^(A+p+7*u))*F.card*H := by rw [pow_add l (A+p) (7*u),pow_add l A p]; field_simp; ring
  rw [hid] at h
  apply (div_le_iff₀ (pow_pos hp _)).mpr
  apply le_of_mul_le_mul_right _ hh
  rw [mul_comm (D:ℝ) (H:ℝ)]
  apply h.trans
  rw [pow_succ l (A+p+7*u)]
  linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg (mul_nonneg (pow_nonneg hp.le (A+p+7*u)) (Nat.cast_nonneg F.card)) hh.le)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- On all but few integer starts, a whole dyadic range of two smooth factors and bounded outer coefficients cancels on the minor arcs. -/
private theorem smooth_block_minor (A b p C : ℕ) : ∃ K : ℕ, ∀ᶠ G : ℕ in Filter.atTop, ∀ H M N D : ℕ,
    (G:ℝ)^(17/36:ℝ) ≤ H → H ≤ G → RootScale b G H → 0 < D → (D:ℝ) ≤ (G:ℝ)^(1/40:ℝ) →
    (G:ℝ)^(5/12:ℝ) ≤ M → M ≤ N → N ≤ G → (M:ℝ)*N*D ≤ (C:ℝ)*G → ∀ S ⊆ Ico D (C*D+1),
    (∀ d∈S,(d:ℝ) ≤ (G:ℝ)^(1/40:ℝ) ∧ d*M^2 ≤ 6*G) →
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ G/(Real.log G)^A ∧ ∀ x∈Ico G (2*G), x∉E → ∀ t ≤ H,
    ∀ z : ℂ, ‖z‖=1 → ¬MinorArcs.nearRational G H K K z → ∀ α : ℕ→ℂ, (∀ d∈S, ‖α d‖ ≤ (Real.log G)^p) →
    ∀ Z j i i' b₁ b₂ : ℕ, i < j+1 → i' < j+1 → (∀ n : ℕ,ShortAPBoxedHB.boxFactor Z j i' b₂ n≠0 → n ≤ N) →
    ‖∑ d∈S,α d*(∑ r∈ambient (x/d) ((x+t)/d-x/d) M,pairWeight Z j i i' b₁ b₂ (z^d) r)‖ ≤ H/(Real.log G)^A := by
  let B := A+p+5
  let v := A+B+3+1
  let ρ := A+p+3
  let u := v+ρ+4
  let a := A+p+7*u+1
  let r := u*6000+1
  obtain ⟨K,hreturn⟩ := cofactor_periods a r 1
  refine ⟨K,?_⟩
  filter_upwards [hreturn,shallow_family A B b (C:ℝ),physical_tangent_parameters b u,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 100000 ((C:ℝ)+1)),
    Filter.eventually_ge_atTop (3:ℕ)] with G hreturn hsh hgeo hlog hG
  intro H M N D hlo hHG hr hD hDcap hM hMN hNG hprod S hS hphys
  let l := Real.log (G:ℝ)
  let P := l^u
  let V := l^v
  have hl : 100000 ≤ l := le_of_max_le_left hlog
  have hlC : (C:ℝ)+1 ≤ l := le_of_max_le_right hlog
  have hl1 : 1 ≤ l := by linarith
  have hlp : 0 < l := by linarith
  have hx : 0 < (G:ℝ) := by exact_mod_cast (show 0 < G by omega)
  have hx1 : 1 ≤ (G:ℝ) := by exact_mod_cast (show 1 ≤ G by omega)
  have hh := (Real.rpow_pos_of_pos hx _).trans_le hlo
  have hH : 0 < H := by exact_mod_cast hh
  have hm : 0 < M := by exact_mod_cast (Real.rpow_pos_of_pos hx _).trans_le hM
  have hDr : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  have hDp : 0 < (D:ℝ) := by linarith
  have hdN : ((C*D+1:ℕ):ℝ) ≤ l*D := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hlC hDp.le,hDr]
  have hSc : (S.card:ℝ) ≤ l*D := calc
    _ ≤ ((C*D+1:ℕ):ℝ) := by exact_mod_cast ((card_le_card hS).trans (by rw [Nat.card_Ico]; omega) : S.card ≤ C*D+1)
    _ ≤ _ := hdN
  have hdp (d : ℕ) (hd : d∈S) : 0 < d := hD.trans_le (mem_Ico.mp (hS hd)).1
  obtain ⟨E,hE,hgood⟩ := hsh H M N D hlo hHG hr hM hMN hNG hprod S hSc (fun d hd => ⟨hdp d hd,hphys d hd⟩)
  refine ⟨E,hE,?_⟩
  intro x hxI he t ht z hz hoff α hα Z j i i' b₁ b₂ hi hi' hncap
  let y := fun d => x/d
  let h := fun d => H/d+1
  let len := fun d => (x+t)/d-x/d
  let Q := fun d => tangentDen G H d M
  let reg := fun d => ambient (y d) (len d) M
  let f := fun d => pairWeight Z j i i' b₁ b₂ (z^d)
  have gp (d : ℕ) (hd : d∈S) := hgeo H d M hlo hHG hr (hdp d hd) (hphys d hd).1 hM (hphys d hd).2 x hxI
  have pick (d : ℕ) : ∃ g : ℕ×ℕ→ℚ,d∈S →
      (∀ p∈reg d,(g p).den ≤ Q d ∧ 0 ≤ (g p).num ∧ (g p).num.natAbs.Coprime (g p).den ∧ Nat.dist ((g p).den*p.2) ((g p).num.natAbs*p.1) ≤ p.1/Q d) ∧
      (∀ p∈reg d,∀ a∈reg d,∀ r∈reg d,slope p ≤ slope a → slope a ≤ slope r → g p=g r → g a=g p) := by
    by_cases hg : d∈S
    · obtain ⟨g,ha,hb⟩ := assigned_directions (y d) (len d) hm (Q:=Q d) (by have h := (gp d hg).2.2.2.1; change 128 ≤ Q d at h; omega)
      exact ⟨g,fun _ => ⟨ha,hb⟩⟩
    · exact ⟨fun _ => 0,fun he => (hg he).elim⟩
  choose label hlabel using pick
  let W := fun d => (reg d).filter (fun p => (Q d:ℝ) ≤ V*(label d p).den)
  let g := fun d => ‖∑ p∈W d,f d p‖
  have hP : 100000 ≤ P := hl.trans (by simpa only [pow_one] using pow_le_pow_right₀ hl1 (by dsimp only [u]; omega : 1 ≤ u))
  have hPp : 0 < P := by linarith
  have hweight : 432*l^2 ≤ P := calc
    _ ≤ l*l^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = l^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [u]; omega)
  have hlocal (d : ℕ) (hd : d∈S) : g d ≤ P^7*(h d:ℝ) ∧
      ((h d:ℝ)/P ≤ g d → ∃ k : ℕ,0 < k ∧ (k:ℝ) ≤ P^6000 ∧ ‖(z^d)^k-1‖ ≤ P^6000/(h d:ℝ)) := by
    obtain ⟨hy,hhy,_,hQ,_,hM2,hbal,hq,hu,hL,hcap,hcap'⟩ := gp d hd
    let n := ⌈3*(Q d:ℝ)*(y d)/(M:ℝ)^2⌉₊
    let L := (h d:ℝ)*(Q d)/M
    have hhG : y d+len d ≤ 3*G := by
      dsimp only [y,len]; rw [Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right x t))]
      apply (Nat.div_le_self ..).trans
      have he := (mem_Ico.mp hxI).2; omega
    have hcl : 80*(h d:ℝ) ≤ P*(h d:ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hcl' : (h d:ℝ) ≤ P*((n:ℝ)*(Q d)*L^2) := le_trans hcap' (mul_le_mul_of_nonneg_right (by linarith : 32 ≤ P) (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg (Q d))) (sq_nonneg L)))
    exact wide_direction_period hy (Nat.succ_pos _) hm (divided_length x t H (hdp d hd) ht) hhy hG hhG hP (one_le_pow₀ hl1)
      (pow_le_pow_right₀ hl1 (by dsimp only [u]; omega : v ≤ u)) hweight hQ hM2 (Nat.le_ceil _) rfl hbal hq hu hL
      (hcap.trans hcl) hcl' (label d) (hlabel d hd).1 (hlabel d hd).2 Z j i i' b₁ b₂ hi hi' (by rw [norm_pow,hz,one_pow])
  have hsize (d : ℕ) (hd : d∈S) : (H:ℝ)/d ≤ h d ∧ (h d:ℝ) ≤ 2*((H:ℝ)/D) := by
    have hDH := (hphys d hd).1.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/40:ℝ) ≤ 17/36)).trans hlo)
    have hdr : 0 < (d:ℝ) := by exact_mod_cast hdp d hd
    refine ⟨by simpa only [h,Nat.cast_add,Nat.cast_one] using (division_gap H (hdp d hd)).le,?_⟩
    have he := Nat.cast_div_le (α:=ℝ) (m:=H) (n:=d)
    dsimp only [h]; push_cast
    linarith only [he,(one_le_div hdr).mpr hDH,div_le_div_of_nonneg_left hh.le hDp (Nat.cast_le.mpr (mem_Ico.mp (hS hd)).1)]
  have hsmall (d : ℕ) (hd : d∈S) :
      ‖∑ r∈reg d,f d r‖ ≤ 9*l^2*(shallowCount G H M N v d x:ℝ)+g d := by
    rw [←sum_sdiff (f:=f d) (show W d ⊆ reg d from filter_subset ..)]
    apply (norm_add_le ..).trans (add_le_add _ le_rfl)
    exact narrow_rows hG hxI ht hHG (hdp d hd) hm (Q:=Q d) rfl Z j i i' b₁ b₂ (z^d) (by rw [norm_pow,hz,one_pow]) hncap (label d) (hlabel d hd).1
  by_contra! hhit
  have hsum : (H:ℝ)/l^A ≤ l^p*(9*l^2*(∑ d∈S,(shallowCount G H M N v d x:ℝ))+∑ d∈S,g d) := by
    apply hhit.le.trans ((norm_sum_le ..).trans _)
    rw [show 9*l^2*(∑ d∈S,(shallowCount G H M N v d x:ℝ))=∑ d∈S,9*l^2*(shallowCount G H M N v d x:ℝ) by rw [mul_sum],←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro d hd
    rw [norm_mul]
    exact mul_le_mul (hα d hd) (hsmall d hd) (norm_nonneg _) (pow_nonneg hlp.le _)
  have herr : l^p*(9*l^2*∑ d∈S,(shallowCount G H M N v d x:ℝ)) ≤ (H:ℝ)/(2*l^A) := calc
    _ ≤ l^p*(9*l^2*((H:ℝ)/l^B)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgood x hxI he) (by positivity)) (pow_nonneg hlp.le _)
    _ = ((H:ℝ)/l^A)*(9/l^3) := by dsimp only [B]; rw [pow_add l (A+p) 5,pow_add l A p]; field_simp
    _ ≤ ((H:ℝ)/l^A)*(1/2) := mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (pow_pos hlp _) (by norm_num : (0:ℝ) < 2)).mpr (by
          have h := pow_le_pow_right₀ hl1 (by norm_num : 1 ≤ 3); rw [pow_one] at h; linarith)) (by positivity)
    _ = _ := by ring
  have hmass : (H:ℝ)/(2*l^A) ≤ l^p*∑ d∈S,g d := by
    linarith only [hsum,herr,show (H:ℝ)/l^A=H/(2*l^A)+H/(2*l^A) by ring]
  let F := S.filter (fun d => (H:ℝ)/(D*l^ρ) ≤ g d)
  have hF : (D:ℝ)/l^a ≤ F.card := outer_mass_selection (A:=A) (p:=p) (u:=u) (by linarith : 8 ≤ l) hD hH S g hSc (fun d hd =>
    (hlocal d hd).1.trans (calc _ ≤ P^7*(2*((H:ℝ)/D)) := mul_le_mul_of_nonneg_left (hsize d hd).2 (pow_nonneg hPp.le _)
                               _ = 2*l^(7*u)*H/D := by dsimp only [P]; rw [Nat.mul_comm 7 u,pow_mul]; ring)) hmass
  apply hoff (hreturn H D (C*D+1) hlo hD hDcap (by simpa only [pow_one] using hdN) F ((filter_subset ..).trans hS) hF z hz _)
  intro d hd
  obtain ⟨hdS,hg⟩ := mem_filter.mp hd
  have hthreshold : (h d:ℝ)/P ≤ g d := by
    apply le_trans _ hg
    have hlP : 2*l^ρ ≤ P := calc
      _ ≤ l*l^ρ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlp.le _)
      _ = l^(ρ+1) := by rw [pow_succ l ρ,mul_comm]
      _ ≤ _ := pow_le_pow_right₀ hl1 (by dsimp only [u]; omega)
    calc _ ≤ (2*((H:ℝ)/D))/P := div_le_div_of_nonneg_right (hsize d hdS).2 hPp.le
         _ ≤ _ := (div_le_div_iff₀ hPp (mul_pos hDp (pow_pos hlp _))).mpr (by
           have he : (2*((H:ℝ)/D))*(D*l^ρ)=H*(2*l^ρ) := by field_simp
           rw [he]; exact mul_le_mul_of_nonneg_left hlP hh.le)
  obtain ⟨q,hq,hqc,hhit⟩ := (hlocal d hdS).2 hthreshold
  have hdn : (d:ℝ) ≤ l*D := (Nat.cast_le.mpr (mem_Ico.mp (hS hdS)).2.le).trans hdN
  have hdr : 0 < (d:ℝ) := by exact_mod_cast hdp d hdS
  refine ⟨q,hq,hqc.trans ?_,hhit.trans ?_⟩
  · change (l^u)^6000 ≤ l^(u*6000+1)
    rw [←pow_mul]; exact pow_le_pow_right₀ hl1 (Nat.le_succ _)
  · calc _ ≤ P^6000/((H:ℝ)/d) := div_le_div_of_nonneg_left (pow_nonneg hPp.le _) (div_pos hh hdr) (hsize d hdS).1
         _ = l^(u*6000)*d/H := by dsimp only [P]; rw [pow_mul]; field_simp
         _ ≤ l^(u*6000)*(l*D)/H := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdn (pow_nonneg hlp.le _)) hh.le
         _ = _ := by change _=l^(u*6000+1)*D/H; rw [pow_succ l (u*6000)]; ring

private theorem one_le_scale_nat {b : ℕ} (hb : 1 ≤ ShortAPDyadicPartition.scale b) :
    ∃ M : ℕ, 0 < M ∧ (M:ℝ)=ShortAPDyadicPartition.scale b := by
  cases b with
  | zero => norm_num [ShortAPDyadicPartition.scale] at hb
  | succ b =>
    refine ⟨2^b,pow_pos (by decide) _,?_⟩
    simp only [ShortAPDyadicPartition.scale,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    ring

private theorem smooth_support {j i : ℕ} (hi : i < j+1) (U b n : ℕ) (h : ShortAPBoxedHB.boxFactor U j i b n≠0) :
    ShortAPDyadicPartition.scale b ≤ n ∧ (n:ℝ) < 4*ShortAPDyadicPartition.scale b := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun he => h (by rw [he]; exact ArithmeticFunction.map_zero))
  have hp := ShortAPDyadicPartition.scale_pos b
  have hcoef := ShortAPSmoothedFactor.boxFactor_coeff (H:=U) (b:=b) hi hn
  change (ShortAPBoxedHB.boxFactor U j i b n:ℂ)=_ at hcoef
  have hw : ShortAPDyadicPartition.smoothWeight ((n:ℝ)/ShortAPDyadicPartition.scale b)≠0 := by
    intro he
    have hz : (ShortAPBoxedHB.boxFactor U j i b n:ℂ)=0 := by rw [hcoef]; simp only [ShortAPSmoothedFactor.smoothCutoff,he,Complex.ofReal_zero,mul_zero]
    exact h (Complex.ofReal_eq_zero.mp hz)
  have hc := ShortAPDyadicPartition.support_smoothWeight (Set.mem_ofPred_eq.mpr hw)
  exact ⟨(by simpa only [one_mul] using (lt_div_iff₀ hp).mp hc.1 : ShortAPDyadicPartition.scale b < n).le,(div_lt_iff₀ hp).mp hc.2⟩

private theorem remove_outside_scale {G H x t M : ℕ} (hx : x∈Ico G (2*G)) (ht : t ≤ H) (hHG : H ≤ G)
    (I : Finset ℕ) (hd : ∀ d∈I,0 < d) (α : ℕ→ℂ) (Z j i i' b b' : ℕ) (w : ℂ)
    (hmin : ∀ n : ℕ,ShortAPBoxedHB.boxFactor Z j i' b' n≠0 → M ≤ 2*n) :
    let g := fun d => α d*(∑ p∈ambient (x/d) ((x+t)/d-x/d) M,pairWeight Z j i i' b b' (w^d) p)
    (∑ d∈I,g d)=∑ d∈I.filter (fun d => d*M^2 ≤ 6*G),g d := by
  dsimp only
  symm
  apply sum_subset (filter_subset ..)
  intro d hdI hout
  have hbig : 6*G < d*M^2 := lt_of_not_ge (fun he => hout (mem_filter.mpr ⟨hdI,he⟩))
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro p hp
  have he := (mem_filter.mp hp).2
  rw [Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right x t))] at he
  have hprod := (product_in_window (hd d hdI)).mp he
  have hm := (mem_Ico.mp (mem_product.mp (mem_filter.mp hp).1).1).1
  have hzero : ShortAPBoxedHB.boxFactor Z j i' b' p.2=0 := by
    by_contra h
    have hs : d*M^2 ≤ 2*(d*p.1*p.2) := by
      rw [sq]
      exact (Nat.mul_le_mul_left d (Nat.mul_le_mul hm (hmin _ h))).trans_eq (by ring)
    have h₁ := (mem_Ioc.mp hprod).2
    have h₂ := (mem_Ico.mp hx).2
    omega
  simp only [pairWeight,hzero,Complex.ofReal_zero,mul_zero,zero_mul]

private theorem union_exceptions {ι : Type*} [DecidableEq ι] (I : Finset ι) (P : ι→ℕ→Prop) {V : ℝ}
    (h : ∀ i∈I, ∃ E : Finset ℕ,(E.card:ℝ) ≤ V ∧ ∀ x∉E,P i x) :
    ∃ E : Finset ℕ,(E.card:ℝ) ≤ I.card*V ∧ ∀ x∉E,∀ i∈I,P i x := by
  choose B hB hv using (fun i : ↥I => h i i.property)
  let E := I.attach.biUnion B
  refine ⟨E,?_,?_⟩
  · have hh : (E.card:ℝ) ≤ ∑ i∈I.attach,((B i).card:ℝ) := by exact_mod_cast (card_biUnion_le (s:=I.attach) (t:=B))
    exact hh.trans ((sum_le_sum (fun i _ => hB i)).trans_eq (by rw [sum_const,card_attach,nsmul_eq_mul]))
  · intro x hx i hi; exact hv ⟨i,hi⟩ x (fun h => hx (mem_biUnion.mpr ⟨⟨i,hi⟩,mem_attach ..,h⟩))

private def pairConstant (k : ℕ) := 24*(2^(2*k)+4^(2*k)+1)

/-- The natural supports provide two integer dyadic intervals for the shorter smooth slot. -/
private theorem ordered_pair_geometry {G k Z : ℕ} (hG : 2 ≤ G) (hdim : 12*(2:ℝ)^(2*k) ≤ (G:ℝ)^(5/12:ℝ))
    (j : Fin k) (d : ShortAPBoxedHB.Choice j.val) (hd : d∈ShortAPBoxedHB.activeChoices (3*G) Z j.val G (3*G:ℕ))
    (i i' : ↥(ShortAPBoxedHB.blockIndices j.val)) (hne : i≠i')
    (hM : (G:ℝ)^(5/12:ℝ) < ShortAPDyadicPartition.scale (d i.val i.property))
    (hord : ShortAPDyadicPartition.scale (d i.val i.property) ≤ ShortAPDyadicPartition.scale (d i'.val i'.property)) :
    let S := (ShortAPBoxedHB.blockIndices j.val).attach \ {i,i'}
    let R := ShortPrimeWindows.groupLength d S
    let D := ⌈R⌉₊
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ (M:ℝ)=ShortAPDyadicPartition.scale (d i.val i.property) ∧
      (N:ℝ)=ShortAPDyadicPartition.scale (d i'.val i'.property) ∧ M ≤ N ∧ 4*N ≤ G ∧
      (2*(M:ℝ))*(4*N)*D ≤ (pairConstant k:ℝ)*G ∧ 0 < D ∧
      ∀ n : ℕ, ShortPrimeWindows.groupFactor Z d S n≠0 → D ≤ n ∧ n ≤ pairConstant k*D := by
  let I := (ShortAPBoxedHB.blockIndices j.val).attach
  let F : Finset (↥(ShortAPBoxedHB.blockIndices j.val)) := {i,i'}
  let S := I \ F
  let s := fun t : ↥(ShortAPBoxedHB.blockIndices j.val) => ShortAPDyadicPartition.scale (d t.val t.property)
  let R := ShortPrimeWindows.groupLength d S
  let D := ⌈R⌉₊
  let B := (2:ℝ)^(2*k)
  let C := pairConstant k
  have hr : 0 < R := prod_pos (fun t _ => ShortAPDyadicPartition.scale_pos _)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hS : S.card ≤ 2*k := (card_le_card sdiff_subset).trans (by simpa only [I,card_attach,ShortAPBoxedHB.blockIndices,card_range] using Nat.mul_le_mul_left 2 j.isLt)
  have hsub : F ⊆ I := fun _ _ => mem_attach ..
  have hOne : 1 ≤ (2:ℝ)^S.card*R := calc
    _ = ∏ _t∈S,(1:ℝ) := by simp
    _ ≤ ∏ t∈S,2*s t := prod_le_prod₀ (fun _ _ => zero_le_one) (fun t _ => by have h := ShortAPDyadicPartition.one_half_le_scale (d t.val t.property); change 1/2 ≤ s t at h; linarith)
    _ = _ := by rw [prod_mul_distrib,prod_const]; rfl
  have hBOne : 1 ≤ B*R := hOne.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hS) hr.le)
  have hDcap : (D:ℝ) ≤ (B+1)*R := by have h := (Nat.ceil_lt_add_one hr.le).le; change (D:ℝ) ≤ R+1 at h; linarith only [h,hBOne]
  have hx1 : 1 ≤ (G:ℝ) := by exact_mod_cast (show 1 ≤ G by omega)
  have hmin := (Real.one_le_rpow hx1 (by norm_num : (0:ℝ) ≤ 5/12)).trans hM.le
  obtain ⟨M,hmp,hMs⟩ := one_le_scale_nat hmin
  obtain ⟨N,hnp,hNs⟩ := one_le_scale_nat (hmin.trans hord)
  have hprod : R*(M:ℝ)*N ≤ 3*G := by
    have h := (ShortAPBoxedHB.active_box_scales hd).2
    have he : ShortAPBoxedHB.scales j.val d=R*(M:ℝ)*N := calc
      _ = (∏ t∈S,s t)*(∏ t∈F,s t) := (prod_sdiff hsub).symm
      _ = _ := by dsimp only [F]; rw [prod_insert ((by simpa only [mem_singleton] using hne : i∉{i'})),prod_singleton,hMs,hNs]; change R*(s i*s i')=R*s i*s i'; ring
    rw [he] at h; simpa only [Nat.cast_mul,Nat.cast_ofNat] using h
  have hsize : 12*B ≤ (M:ℝ) := hdim.trans (hM.le.trans_eq hMs.symm)
  have hRM : 12 ≤ R*(M:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hBOne (by norm_num : (0:ℝ) ≤ 12),mul_le_mul_of_nonneg_left hsize hr.le]
  have hNcap : (4:ℝ)*N ≤ G := by linarith only [hprod,mul_le_mul_of_nonneg_right hRM (Nat.cast_nonneg N)]
  have hC : 24*(B+1) ≤ (C:ℝ) := by dsimp only [B,C,pairConstant]; push_cast; linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 4) (2*k)]
  have hg : (2*(M:ℝ))*(4*N)*D ≤ (C:ℝ)*G := calc
    _ ≤ (2*(M:ℝ))*(4*N)*((B+1)*R) := mul_le_mul_of_nonneg_left hDcap (by positivity)
    _ = (8*(B+1))*(R*M*N) := by ring
    _ ≤ (8*(B+1))*(3*G) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg G)]
  refine ⟨M,N,hmp,hnp,hMs,hNs,by exact_mod_cast (hMs.le.trans (hord.trans_eq hNs.symm)),by exact_mod_cast hNcap,hg,Nat.ceil_pos.mpr hr,?_⟩
  intro n hn
  obtain ⟨hl,hu⟩ := ShortPrimeWindows.group_support Z d S hn
  refine ⟨Nat.ceil_le.mpr hl,?_⟩
  have hq : (4:ℝ)^(2*k) ≤ (C:ℝ) := by dsimp only [C,pairConstant]; push_cast; linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (2*k),pow_nonneg (by norm_num : (0:ℝ) ≤ 4) (2*k)]
  have he := hu.trans (mul_le_mul ((pow_le_pow_right₀ (by norm_num) hS).trans hq) (Nat.le_ceil R) hr.le (Nat.cast_nonneg C))
  exact_mod_cast he

open ShortAPBoxedHB ShortAPDyadicPartition ShortAPHeathBrown ShortPrimeWindows

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem ordered_pair_estimate (A b k : ℕ) : ∃ K : ℕ, ∀ᶠ G : ℕ in Filter.atTop, ∀ H : ℕ,
    (G:ℝ)^(17/36:ℝ) ≤ H → H ≤ G → RootScale b G H →
    ∀ d∈family G k, ∀ i i' : ↥(blockIndices d.1.val), i≠i' → i.val < d.1.val+1 → i'.val < d.1.val+1 →
    (G:ℝ)^(5/12:ℝ) < scale (d.2 i.val i.property) → scale (d.2 i.val i.property) ≤ scale (d.2 i'.val i'.property) →
    (∀ n : ℕ,groupFactor (rangeCutoff ((3*G:ℕ):ℝ) k) d.2 ((blockIndices d.1.val).attach \ {i,i'}) n≠0 →
        (n:ℝ) ≤ (G:ℝ)^(1/40:ℝ)) →
    ∃ E : Finset ℕ,(E.card:ℝ) ≤ 3*G/(Real.log G)^A ∧ ∀ x∈Ico G (2*G),x∉E → ∀ t ≤ H, ∀ z : ℂ, ‖z‖=1 →
      ¬MinorArcs.nearRational G H K K z → ‖boxSum G x t d (fun n => z^n)‖ ≤ 3*H/(Real.log G)^A := by
  let C := pairConstant k
  obtain ⟨p,hp⟩ := group_truncation A k
  obtain ⟨K,hK⟩ := smooth_block_minor A b p C
  refine ⟨K,?_⟩
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hp,hK,((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/12)).comp hn).eventually_ge_atTop (12*(2:ℝ)^(2*k)),
    Filter.eventually_ge_atTop (3:ℕ)] with G hTr hBlock hbig hG
  intro H hlo hHG hr d hd i i' hne hi hi' hMs hord hsupp
  let I := (blockIndices d.1.val).attach
  let F : Finset (↥(blockIndices d.1.val)) := {i,i'}
  let R := I \ F
  let D := ⌈groupLength d.2 R⌉₊
  let Z := rangeCutoff ((3*G:ℕ):ℝ) k
  let f₁ := boxFactor Z d.1.val i.val (d.2 i.val i.property)
  let f₂ := boxFactor Z d.1.val i'.val (d.2 i'.val i'.property)
  let α := groupFactor Z d.2 R
  let l := Real.log (G:ℝ)
  let α' := MinorArcs.clipCoefficient α (l^p)
  have hcomp : I \ R=F := by
    ext v
    have hu : v∈I := mem_attach ..
    simp only [R,mem_sdiff,hu,true_and,not_not]
  have hpair : groupFactor Z d.2 F=f₁*f₂ := by change (∏ t∈{i,i'},boxFactor Z d.1.val t.val (d.2 t.val t.property))=_; rw [prod_insert ((by simpa only [mem_singleton] using hne : i∉{i'})),prod_singleton]
  have hbox : boxProduct Z d.1.val d.2=α*(f₁*f₂) := (split_box Z d.2 R).trans (by change α*groupFactor Z d.2 (I \ R)=_; rw [hcomp,hpair])
  have hactive : ∃ n : ℕ,α n≠0 := by
    obtain ⟨n,_,hn⟩ := (mem_filter.mp (mem_sigma.mp hd).2).2
    by_contra! h
    have hz : α=0 := by ext m; exact h m
    apply hn; rw [hbox,hz,zero_mul]; rfl
  obtain ⟨M,N,hmp,hnp,hMe,hNe,hMN,hNG,hprod,hD,hα⟩ := ordered_pair_geometry (by omega : 2 ≤ G) hbig d.1 d.2 (mem_sigma.mp hd).2 i i' hne hMs hord
  change (2*(M:ℝ))*(4*N)*D ≤ (C:ℝ)*G at hprod
  change 0 < D at hD
  have hDcap : (D:ℝ) ≤ (G:ℝ)^(1/40:ℝ) := by
    obtain ⟨n,hn⟩ := hactive
    exact (Nat.cast_le.mpr (hα n hn).1).trans (hsupp n hn)
  have hlp : 0 < l := Real.log_pos (by exact_mod_cast (show 1 < G by omega))
  have hH : 0 < H := by
    have hx : 0 < (G:ℝ) := by exact_mod_cast (show 0 < G by omega)
    exact_mod_cast (Real.rpow_pos_of_pos hx _).trans_le hlo
  let S := (Ico D (C*D+1)).filter (fun d => α d≠0)
  have hS : S ⊆ Ico D (C*D+1) := filter_subset ..
  have hSd (n : ℕ) (hn : n∈S) : 0 < n := hD.trans_le (mem_Ico.mp (hS hn)).1
  have hsα (n : ℕ) (hn : α' n≠0) : n∈S := by
    have ha : α n≠0 := by
      intro h; apply hn; change (if |α n| ≤ l^p then α n else 0)=0; rw [h]; split <;> rfl
    obtain ⟨h₁,h₂⟩ := hα n ha
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁,Nat.lt_succ_of_le h₂⟩,ha⟩
  have hclip (n : ℕ) : ‖(α' n:ℂ)‖ ≤ l^p := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    change |if |α n| ≤ l^p then α n else 0| ≤ l^p
    split
    · rename_i h; exact h
    · simpa only [abs_zero] using pow_nonneg hlp.le p
  have hsupport₁ (n : ℕ) (hn : f₁ n≠0) : M ≤ n ∧ n < 4*M := by
    obtain ⟨hh,hr⟩ := smooth_support hi Z (d.2 i.val i.property) n hn
    rw [←hMe] at hh hr
    exact ⟨by exact_mod_cast hh,by exact_mod_cast hr⟩
  have hsupport₂ (n : ℕ) (hn : f₂ n≠0) : N ≤ n ∧ n ≤ 4*N := by
    obtain ⟨hh,hr⟩ := smooth_support hi' Z (d.2 i'.val i'.property) n hn
    rw [←hNe] at hh hr
    exact ⟨by exact_mod_cast hh,by exact_mod_cast hr.le⟩
  let mass := fun (m x t : ℕ) (z : ℂ) => ∑ e∈S,(α' e:ℂ)*
    (∑ r∈ambient (x/e) ((x+t)/e-x/e) m,(f₁ r.1:ℂ)*(f₂ r.2:ℂ)*(z^e)^(r.1*r.2))
  have block (m : ℕ) (hm : M ≤ m) (hmu : m ≤ 2*M) : ∃ E : Finset ℕ,(E.card:ℝ) ≤ G/l^A ∧
      ∀ x∈Ico G (2*G),x∉E → ∀ t ≤ H, ∀ z : ℂ,‖z‖=1 → ¬MinorArcs.nearRational G H K K z → ‖mass m x t z‖ ≤ H/l^A := by
    let S' := S.filter (fun d => d*m^2 ≤ 6*G)
    have hM : (G:ℝ)^(5/12:ℝ) ≤ m := hMs.le.trans (hMe.symm.le.trans (Nat.cast_le.mpr hm))
    have hN : m ≤ 4*N := hmu.trans (by omega)
    have hpr : (m:ℝ)*((4*N:ℕ):ℝ)*D ≤ (C:ℝ)*G := by
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hmu) (by positivity)) (Nat.cast_nonneg D)).trans hprod
    obtain ⟨E,hE,hgood⟩ := hBlock H m (4*N) D hlo hHG hr hD hDcap hM hN hNG hpr S' ((filter_subset ..).trans hS)
      (fun e he => ⟨hsupp e (mem_filter.mp (mem_filter.mp he).1).2,(mem_filter.mp he).2⟩)
    refine ⟨E,hE,?_⟩
    intro x hx he t ht z hz hoff
    have hcut := remove_outside_scale hx ht hHG S hSd (fun e => (α' e:ℂ)) Z d.1.val i.val i'.val (d.2 i.val i.property) (d.2 i'.val i'.property) z
      (M:=m) (fun n hn => hmu.trans (Nat.mul_le_mul_left 2 (hMN.trans (hsupport₂ n hn).1)))
    change ‖∑ e∈S,(α' e:ℂ)*∑ r∈ambient (x/e) ((x+t)/e-x/e) m,pairWeight Z d.1.val i.val i'.val (d.2 i.val i.property) (d.2 i'.val i'.property) (z^e) r‖ ≤ _
    rw [hcut]
    exact hgood x hx he t ht z hz hoff (fun e => (α' e:ℂ)) (fun e _ => hclip e) Z d.1.val i.val i'.val
      (d.2 i.val i.property) (d.2 i'.val i'.property) hi hi' (fun n hn => (hsupport₂ n hn).2)
  obtain ⟨E₀,hE₀,hgood₀⟩ := hTr H hH hHG
  obtain ⟨E₁,hE₁,hgood₁⟩ := block M le_rfl (by omega)
  obtain ⟨E₂,hE₂,hgood₂⟩ := block (2*M) (by omega) le_rfl
  refine ⟨E₀ ∪ E₁ ∪ E₂,?_,?_⟩
  · have he : ((E₀ ∪ E₁ ∪ E₂).card:ℝ) ≤ (E₀.card:ℝ)+E₁.card+E₂.card := by exact_mod_cast (card_union_le (E₀ ∪ E₁) E₂).trans (Nat.add_le_add_right (card_union_le E₀ E₁) E₂.card)
    change (E₀.card:ℝ) ≤ G/l^A at hE₀
    change _ ≤ 3*(G:ℝ)/l^A
    linarith only [he,hE₀,hE₁,hE₂,show 3*(G:ℝ)/l^A=G/l^A+G/l^A+G/l^A by ring]
  · intro x hx he t ht z hz hoff
    have herr := hgood₀ x hx (fun hbad => he (mem_union_left _ (mem_union_left _ hbad))) t ht Z d.1 d.2 R false
    change (∑ n∈Ioc x (x+t),|boxProduct Z d.1.val d.2 n-(α'*groupFactor Z d.2 (I \ R)) n|) ≤ (H:ℝ)/l^A at herr
    rw [hcomp,hpair] at herr
    let actual := boxSum G x t d (fun n => z^n)
    let value := MinorArcs.intervalSum (α'*(f₁*f₂)) x t z
    have hv : value=mass M x t z+mass (2*M) x t z := by
      rw [show value=∑ e∈S,(α' e:ℂ)*MinorArcs.intervalSum (f₁*f₂) (x/e) ((x+t)/e-x/e) (z^e) from scaled_window_convolution α' (f₁*f₂) S hSd hsα x t z]
      dsimp only [mass]
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro e _
      rw [smooth_regions f₁ f₂ hmp hsupport₁,mul_add]
    have hdiff : ‖actual-value‖ ≤ (H:ℝ)/l^A := by
      have hid : actual-value=∑ n∈Ioc x (x+t),((boxProduct Z d.1.val d.2 n-(α'*(f₁*f₂)) n:ℝ):ℂ)*z^n := by
        simp only [actual,value,boxSum,MinorArcs.intervalSum,Z,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
      rw [hid]
      apply (norm_sum_le ..).trans
      simpa only [norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs] using herr
    have h₁ := hgood₁ x hx (fun hbad => he (mem_union_left _ (mem_union_right _ hbad))) t ht z hz hoff
    have h₂ := hgood₂ x hx (fun hbad => he (mem_union_right _ hbad)) t ht z hz hoff
    have hvv : ‖value‖ ≤ (H:ℝ)/l^A+H/l^A := hv ▸ (norm_add_le ..).trans (add_le_add h₁ h₂)
    change ‖actual‖ ≤ 3*(H:ℝ)/l^A
    linarith only [norm_le_norm_sub_add actual value,hdiff,hvv,show 3*(H:ℝ)/l^A=H/l^A+H/l^A+H/l^A by ring]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem two_smooth_minor : ShortPrimeWindows.TwoSmoothMinor := by
  intro A b
  let k := 200
  let c := 2*k+2
  let e := A+c+2
  obtain ⟨K,hK⟩ := ordered_pair_estimate e b k
  refine ⟨K,K,?_⟩
  filter_upwards [hK,ShortPrimeWindows.family_log_count k (by decide),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 8 (3*(2:ℝ)^(2*k))),
    Filter.eventually_ge_atTop (2:ℕ)] with G hleaf hfamily hlog hG
  intro H hlo hHG hr
  let l := Real.log (G:ℝ)
  let Z := rangeCutoff ((3*G:ℕ):ℝ) k
  let fam := family G k
  let I := Ico G (2*G)
  let valid := fun (d : BoxSlot k) (F : Finset (↥(blockIndices d.1.val))) =>
    F.card=2 ∧ (∀ i∈F,isSharp d.1.val i.val=false ∧ (G:ℝ)^(5/12:ℝ) < scale (d.2 i.val i.property)) ∧
    ∀ n : ℕ,groupFactor Z d.2 ((blockIndices d.1.val).attach \ F) n≠0 → (n:ℝ) ≤ (G:ℝ)^(1/40:ℝ)
  let good := fun (d : BoxSlot k) (x : ℕ) => x∈I → ∀ t ≤ H, ∀ z : ℂ, ‖z‖=1 → ¬MinorArcs.nearRational G H K K z →
    ‖boxSum G x t d (fun n => z^n)‖ ≤ 3*H/l^e
  have hl : 8 ≤ l := le_of_max_le_left hlog
  have hcomb : 3*(2:ℝ)^(2*k) ≤ l := le_of_max_le_right hlog
  have hlp : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hx : 0 < (G:ℝ) := by exact_mod_cast (show 0 < G by omega)
  have hh := (Real.rpow_pos_of_pos hx _).trans_le hlo
  have single (d : BoxSlot k) (hd : d∈fam) (F : Finset (↥(blockIndices d.1.val))) :
      ∃ E : Finset ℕ,(E.card:ℝ) ≤ 3*G/l^e ∧ ∀ x∉E,valid d F → good d x := by
    by_cases h : valid d F
    · obtain ⟨hF,hslots,hrest⟩ := h
      have ordered : ∃ i i' : ↥(blockIndices d.1.val),i≠i' ∧ F={i,i'} ∧ scale (d.2 i.val i.property) ≤ scale (d.2 i'.val i'.property) := by
        obtain ⟨u,v,hne,he⟩ := card_eq_two.mp hF
        rcases le_total (scale (d.2 u.val u.property)) (scale (d.2 v.val v.property)) with h | h
        · exact ⟨u,v,hne,he,h⟩
        · exact ⟨v,u,hne.symm,he.trans (pair_comm u v),h⟩
      obtain ⟨i,i',hne,rfl,hord⟩ := ordered
      obtain ⟨hi,hM⟩ := hslots i (mem_insert_self ..)
      obtain ⟨hi',_⟩ := hslots i' (mem_insert_of_mem (mem_singleton_self _))
      obtain ⟨E,hE,hgood⟩ := hleaf H hlo hHG hr d hd i i' hne (by simpa [isSharp] using hi)
        (by simpa [isSharp] using hi') hM hord hrest
      exact ⟨E,hE,fun x hx _ hi => hgood x hi hx⟩
    · exact ⟨∅,by simp only [card_empty,Nat.cast_zero]; positivity,fun _ _ he => (h he).elim⟩
  have per (d : BoxSlot k) (hd : d∈fam) : ∃ E : Finset ℕ,(E.card:ℝ) ≤ (2:ℝ)^(2*k)*(3*G/l^e) ∧
      ∀ x∉E,∀ F : Finset (↥(blockIndices d.1.val)),valid d F → good d x := by
    let J := (blockIndices d.1.val).attach
    obtain ⟨E,hE,hgood⟩ := union_exceptions J.powerset (fun F x => valid d F → good d x) (fun F _ => single d hd F)
    have hJ : J.card ≤ 2*k := by simpa only [J,card_attach,blockIndices,card_range] using Nat.mul_le_mul_left 2 d.1.isLt
    refine ⟨E,hE.trans ?_,fun x hx F => hgood x hx F (mem_powerset.mpr (fun i _ => mem_attach ..))⟩
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hJ) (by positivity)
  let prop := fun (d : BoxSlot k) x => ∀ F : Finset (↥(blockIndices d.1.val)),valid d F → good d x
  obtain ⟨E,hE,hgood⟩ := union_exceptions fam prop per
  have hFam : (fam.card:ℝ) ≤ l^c := (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k))).trans hfamily
  refine ⟨E,?_,?_⟩
  · apply hE.trans
    calc _ ≤ l^c*((2:ℝ)^(2*k)*(3*G/l^e)) := mul_le_mul_of_nonneg_right hFam (by positivity)
         _ = ((G:ℝ)/l^A)*((3*(2:ℝ)^(2*k))/l^2) := by dsimp only [e]; rw [pow_add l (A+c) 2,pow_add l A c]; field_simp
         _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (sq_pos_of_pos hlp)).mpr (hcomb.trans (by nlinarith only [mul_le_mul_of_nonneg_right hl1 hlp.le])))
  · intro x hx he t ht z hz hoff d hd F hF hslots hrest
    have h := hgood x he d hd F ⟨hF,hslots,hrest⟩ hx t ht z hz hoff
    apply h.trans
    change 3*(H:ℝ)/l^e ≤ H/l^A
    calc _ = ((H:ℝ)/l^A)*(3/l^(c+2)) := by dsimp only [e]; rw [show A+c+2=A+(c+2) by omega,pow_add l A (c+2)]; ring
         _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (pow_pos hlp _)).mpr (by
             have hh := pow_le_pow_right₀ hl1 (by omega : 1 ≤ c+2); rw [pow_one] at hh; linarith))

end HyperbolaCover

/-- The only sum in this estimate has both factors above the twelfth-root cutoff. -/
def BoundedBilinearEstimate : Prop :=
  ∀ A : ℕ, ∃ b J : ℕ, ∃ D : ℝ, 0<D ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → 2≤X →
    (X:ℝ)^(17/36:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
    ∃ B : Finset ℕ, (B.card:ℝ) ≤ D*X/(Real.log X)^A ∧ ∀ x ∈ Ico X (2*X), x ∉ B →
    ∀ t ≤ H, ∀ z : ℂ, ‖z‖=1 → ¬MinorArcs.nearRational X H b J z →
      ‖MinorArcs.boundedBilinear ⌊(X:ℝ)^(1/12:ℝ)⌋₊ ((Real.log X)^(2*(A+1)+6)) x t z‖ ≤ H/(Real.log X)^A

private theorem linear_of_bounded_bilinear (h : BoundedBilinearEstimate) : LinearDiscorrelation := by
  apply linear_of_polylog_minor
  intro A
  let K := A+1
  obtain ⟨b,J,D,hD,T,hbil⟩ := h K
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨S,hS⟩ := Filter.eventually_atTop.mp
    ((MinorArcs.bounded_deep_reduction K).and (ht.eventually_ge_atTop 2))
  refine ⟨max b (K+8),max J (K+9),D+1,by linarith,max S T,?_⟩
  intro X H hX h2 hlo hup
  let l := Real.log (X:ℝ)
  obtain ⟨hred,hl⟩ := hS X (le_of_max_le_left hX)
  change 2≤l at hl
  have hlp : 0<l := by linarith
  have hl1 : 1≤l := by linarith
  have hx1 : 1≤(X:ℝ) := by exact_mod_cast (show 1≤X by omega)
  have hH := (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/3:ℝ)≤17/36)).trans hlo
  have hHX : H≤X := by
    have hh := hup.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3/4:ℝ)≤1))
    rw [Real.rpow_one] at hh
    exact_mod_cast hh
  obtain ⟨E,hE,he⟩ := hred H hH hHX
  obtain ⟨F,hF,hf⟩ := hbil X H (le_of_max_le_right hX) h2 hlo hup
  have hpow : l^A≤l^K := pow_le_pow_right₀ hl1 (Nat.le_succ _)
  refine ⟨E∪F,?_,?_⟩
  · have hc : ((E∪F).card:ℝ) ≤ E.card+F.card := by exact_mod_cast card_union_le E F
    calc _ ≤ _ := hc.trans (add_le_add hE hF)
         _ = (D+1)*X/l^K := by change (X:ℝ)/l^K+D*X/l^K = _; ring
         _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hlp _) hpow
  · intro x hx hnot t htlen z hz hoff
    have hfar := fun hnear => hoff (MinorArcs.near_iff_major.mp hnear)
    have h₁ := he x hx (fun h => hnot (mem_union_left _ h)) _ le_rfl t htlen z hz
      (fun h => hfar (MinorArcs.near_mono hl1 (le_max_right ..) (le_max_right ..) h))
    have h₂ := hf x hx (fun h => hnot (mem_union_right _ h)) t htlen z hz
      (fun h => hfar (MinorArcs.near_mono hl1 (le_max_left ..) (le_max_left ..) h))
    let v := MinorArcs.boundedBilinear ⌊(X:ℝ)^(1/12:ℝ)⌋₊ (l^(2*(K+1)+6)) x t z
    calc
      _ = ‖(twistedError X x t z-v)+v‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le ..
      _ ≤ (H:ℝ)/l^K+H/l^K := add_le_add h₁ h₂
      _ = ((H:ℝ)/l^A)*(2/l) := by dsimp only [K]; rw [pow_succ]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hlp).mpr hl)

def BilinearMinorEstimate : Prop :=
  ∀ K : ℕ, ∃ J : ℕ, ∃ D : ℝ, 0<D ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → 2≤X →
    (X:ℝ)^(17/36:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(3/4:ℝ) →
    ∃ B : Finset ℕ, (B.card:ℝ) ≤ D*X/(Real.log X)^K ∧ ∀ x ∈ Ico X (2*X), x ∉ B →
    ∀ t ≤ H, ∀ z : ℂ, ‖z‖=1 → ¬RationalArcs.onMajorArc X H J z →
      ‖MinorArcs.bilinearTwist X x t z‖ ≤ H/(Real.log X)^K

theorem minor_of_bilinear (hb : BilinearMinorEstimate) : MinorArcDiscorrelation := by
  intro A
  let K := A+1
  obtain ⟨J,D,hD,T,hbil⟩ := hb K
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨U,hU⟩ := Filter.eventually_atTop.mp
    ((MinorArcs.vaughan_typeI_saving K).and (ht.eventually_ge_atTop 2))
  refine ⟨max J (K+22),D,hD,max T U,?_⟩
  intro X H hX hx2 hlo hup
  let l := Real.log (X:ℝ)
  obtain ⟨hshort,hlog⟩ := hU X (le_of_max_le_right hX)
  change 2≤l at hlog
  have hlp : 0<l := by linarith
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1≤X)
  have hHX : H≤X := by
    have hh : (X:ℝ)^(3/4:ℝ) ≤ (X:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3/4:ℝ)≤1)
    exact_mod_cast hup.trans hh
  obtain ⟨B,hB,hgood⟩ := hbil X H (le_of_max_le_left hX) hx2 hlo hup
  have hp : l^A ≤ l^K := pow_le_pow_right₀ (by linarith) (Nat.le_succ A)
  refine ⟨B,hB.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hlp _) hp),?_⟩
  intro x hx hnot t htlen z hz hoff
  have hfar : ¬RationalArcs.onMajorArc X H J z := by
    rintro ⟨w,hw,hq,ha⟩
    exact hoff ⟨w,hw,hq,ha.trans (pow_le_pow_right₀ (by change 1≤l; linarith) (le_max_left ..))⟩
  have hI := hshort H (max J (K+22)) x t (le_max_right ..) hHX hx htlen z hz hoff
  have hII := hgood x hx hnot t htlen z hz hfar
  calc
    ‖twistedError X x t z‖ =
        ‖(twistedError X x t z-MinorArcs.bilinearTwist X x t z)+MinorArcs.bilinearTwist X x t z‖ := by
          rw [sub_add_cancel]
    _ ≤ _ := norm_add_le ..
    _ ≤ H/l^K+H/l^K := add_le_add hI hII
    _ ≤ _ := by
      change _ ≤ (H:ℝ)/l^A
      rw [show K=A+1 from rfl,pow_succ]
      calc
        _ = ((H:ℝ)/l^A)*(2/l) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hlp).mpr hlog)

private theorem same_filter (S : Finset ℕ) (p q : ℕ → Prop)
    (dp : DecidablePred p) (dq : DecidablePred q) (heq : p = q) :
    @Finset.filter ℕ p dp S = @Finset.filter ℕ q dq S := by
  subst q
  rw [Subsingleton.elim dp dq]

/-- The conclusion in the claim receipt. -/
def BalancedEndpoint : Prop := by
  classical
  let missed := fun (n a b : ℕ) => Nat.Coprime n (a*b) ∧ n % 2 = (a+b) % 2 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ a*p+b*q=n ∧ |((a*p : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n ∧ |((b*q : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n
  exact ∀ c E : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → let B := ⌊(Real.log (N : ℝ))^c⌋₊; (((Finset.Icc N (2*N)).filter (fun n => ∃ a ∈ Finset.Icc 1 B, ∃ b ∈ Finset.Icc 1 B, Nat.Coprime a b ∧ missed n a b)).card : ℝ) ≤ C*(N : ℝ)/(Real.log (N : ℝ))^E

private theorem endpoint_of_approximation (h : MangoldtApproximation) : BalancedEndpoint := by
  unfold BalancedEndpoint
  classical
  dsimp only
  intro c E
  obtain ⟨C,hC,T,H⟩ := combined_bound
    (uniform_pairs_of_comparisons (comparisons_of_mangoldt h)) c E
  refine ⟨C,hC,T,?_⟩
  intro N hT hN
  apply le_trans _ (H N hT hN)
  apply Nat.cast_le.mpr
  apply card_le_card
  apply Eq.subset
  unfold combined coefficients missed represented
  apply same_filter
  rfl

theorem endpoint_of_root_linear (h : RootLinearDiscorrelation) : BalancedEndpoint :=
  endpoint_of_approximation (mangoldt_of_root_linear h)

theorem endpoint_of_two_smooth (h : ShortPrimeWindows.TwoSmoothMinor) : BalancedEndpoint :=
  endpoint_of_root_linear (ShortPrimeWindows.root_linear_of_two_smooth h)

theorem endpoint_of_linear (h : LinearDiscorrelation) : BalancedEndpoint :=
  endpoint_of_approximation (mangoldt_of_linear h)

theorem endpoint_of_real_linear (h : RealLinearDiscorrelation) : BalancedEndpoint :=
  endpoint_of_linear (linear_of_real_starts h)

theorem endpoint_of_minor_arcs (h : MinorArcDiscorrelation) : BalancedEndpoint :=
  endpoint_of_linear (linear_of_minor_arcs h)

theorem endpoint_of_bilinear (h : BilinearMinorEstimate) : BalancedEndpoint :=
  endpoint_of_minor_arcs (minor_of_bilinear h)

theorem endpoint_of_bounded_bilinear (h : BoundedBilinearEstimate) : BalancedEndpoint :=
  endpoint_of_linear (linear_of_bounded_bilinear h)

end GoldbachBalancedLinear

theorem Conjectures.Goldbach.BalancedLinearSquareRoot : (by
  classical
  let missed := fun (n a b : ℕ) => Nat.Coprime n (a*b) ∧ n % 2 = (a+b) % 2 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ a*p+b*q=n ∧ |((a*p : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n ∧ |((b*q : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n
  exact ∀ c E : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → let B := ⌊(Real.log (N : ℝ))^c⌋₊; (((Finset.Icc N (2*N)).filter (fun n => ∃ a ∈ Finset.Icc 1 B, ∃ b ∈ Finset.Icc 1 B, Nat.Coprime a b ∧ missed n a b)).card : ℝ) ≤ C*(N : ℝ)/(Real.log (N : ℝ))^E) :=
  GoldbachBalancedLinear.endpoint_of_two_smooth GoldbachBalancedLinear.HyperbolaCover.two_smooth_minor
