import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset

private theorem update (N s t u v : ℝ) (hN : 0 < N) (hs : 0 ≤ s ∧ s ≤ N)
    (ht : 0 ≤ t ∧ t ≤ N) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    |u*v - (s+u)*(t+v)/(N+1) + s*t/N| ≤ N/(N+1) := by
  have hden : 0 < N+1 := by linarith
  have hdiff (a x : ℝ) (ha : 0 ≤ a ∧ a ≤ N) (hx : 0 ≤ x ∧ x ≤ 1) :
      |x - a/N| ≤ 1 := by
    have h := (div_le_one hN).mpr ha.2
    have h' := div_nonneg ha.1 hN.le
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have he : u*v - (s+u)*(t+v)/(N+1) + s*t/N = N/(N+1)*(u-s/N)*(v-t/N) := by
    field_simp
    ring
  rw [he,abs_mul,abs_mul,abs_of_nonneg (div_nonneg hN.le hden.le)]
  have hu' := hdiff s u hs hu
  have hv' := hdiff t v ht hv
  calc
    _ = N/(N+1)*(|u-s/N| * |v-t/N|) := by ring
    _ ≤ N/(N+1)*(1*1) := mul_le_mul_of_nonneg_left (mul_le_mul hu' hv' (abs_nonneg _) zero_le_one) (div_nonneg hN.le hden.le)
    _ = _ := by ring

private noncomputable def center (B : Finset ℕ) (a e : ℕ → ℝ) : ℝ :=
  (∑ n ∈ B,a n*e n) - (∑ n ∈ B,a n)*(∑ n ∈ B,e n)/(B.card:ℝ)

private theorem add_one_bound (B : Finset ℕ) (x : ℕ) (a e : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1) (he : ∀ n, 0 ≤ e n ∧ e n ≤ 1) :
    center (insert x B) a e ≤ center B a e + 1 := by
  by_cases hx : x ∈ B
  · simp [insert_eq_of_mem hx]
  by_cases hB : B = ∅
  · subst B
    simp [center]
  have bound (g : ℕ → ℝ) (hg : ∀ n,0 ≤ g n ∧ g n ≤ 1) :
      0 ≤ (∑ n ∈ B,g n) ∧ (∑ n ∈ B,g n) ≤ (B.card:ℝ) := by
    refine ⟨sum_nonneg fun n _ => (hg n).1,?_⟩
    simpa using sum_le_sum (s:=B) (fun n _ => (hg n).2)
  have hp : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hB)
  have hu := update (B.card:ℝ) (∑ n ∈ B,a n) (∑ n ∈ B,e n) (a x) (e x)
    hp (bound a ha) (bound e he) (ha x) (he x)
  have hle := (le_abs_self _).trans hu
  have hone : (B.card:ℝ)/((B.card:ℝ)+1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  simp only [center,sum_insert hx,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
  rw [add_comm (a x) (∑ n ∈ B,a n), add_comm (e x) (∑ n ∈ B,e n)]
  linarith only [hle,hone]

private theorem compare_cells (F J : Finset ℕ) (sub : J ⊆ F) (a e : ℕ → ℝ)
    (ha : ∀ n,0 ≤ a n ∧ a n ≤ 1) (he : ∀ n,0 ≤ e n ∧ e n ≤ 1) :
    center F a e ≤ center J a e + ((F \ J).card:ℝ) := by
  have bound (T : Finset ℕ) : center (T ∪ J) a e ≤ center J a e + (T.card:ℝ) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      rw [insert_union,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
      exact (add_one_bound (T ∪ J) x a e ha he).trans (by linarith only [ih])
  simpa only [sdiff_union_of_subset sub] using bound (F \ J)

private def bit (A : Finset ℕ) (n : ℕ) : ℝ := if n ∈ A then 1 else 0

private theorem bit_bounds (A : Finset ℕ) (n : ℕ) : 0 ≤ bit A n ∧ bit A n ≤ 1 := by
  simp only [bit]; split <;> norm_num

private theorem bit_prod (A E : Finset ℕ) (n : ℕ) : bit A n * bit E n = bit (A ∩ E) n := by
  by_cases ha : n ∈ A <;> by_cases he : n ∈ E <;> simp [bit,ha,he]

private theorem bit_sum (B A : Finset ℕ) : (∑ n ∈ B,bit A n) = ((B ∩ A).card:ℝ) := by
  simp [bit]

private theorem center_zero (B A E : Finset ℕ) (h : ∀ n ∈ B, n ∉ A) :
    center B (bit A) (bit E) = 0 := by
  have hz (n : ℕ) (hn : n ∈ B) : bit A n = 0 := by simp [bit,h n hn]
  have h1 := sum_eq_zero hz
  have h2 := sum_eq_zero (fun n hn => show bit A n * bit E n = 0 by rw [hz n hn,zero_mul])
  simp only [center,h1,h2,zero_mul,zero_div,sub_zero]

theorem Conjectures.Cuts.Taskb48faaa69fb626809a313f06 : (∀ (x1 x2 : ℕ),   (0 : ℕ) < x2 →     (2 : ℕ) * x2 ≤ x1 →       ∀ (x5 x6 x7 x8 : Finset ℕ),         have x9 : Finset ℕ := Finset.Ico (1 : ℕ) (x1 / x2);         x5 ⊆ Finset.range (x1 + (1 : ℕ)) →           x6 ⊆ Finset.range (x1 + (1 : ℕ)) →             x7 ⊆ Finset.range x2 →               x8 ⊆ x9 →                 (∀ x14 ∈ Finset.range x2, ∀ x16 ∈ x9, x14 + x2 * x16 ∈ x5 ↔ x14 ∈ x7 ∧ x16 ∈ x8) →                   have x15 : Finset ℕ → ℕ → ℝ := fun (x15 : Finset ℕ) (x16 : ℕ) => ↑{x17 ∈ x15 | x17 % x2 = x16}.card;                   have x16 : ℕ → ℝ := fun (x16 : ℕ) => ↑{x17 ∈ x7 | x17 + x2 * x16 ∈ x6}.card;                   ↑(x5 ∩ x6).card - ∑ x17 ∈ Finset.range x2, x15 x5 x17 * (x15 x6 x17 / x15 (Finset.range (x1 + (1 : ℕ))) x17) ≤ ∑ x17 ∈ x8, x16 x17 - ↑x8.card / ↑x9.card * ∑ x17 ∈ x9, x16 x17 + (2 : ℝ) * ↑(Finset.image (fun (x17 : ℕ) => x17 % x2) x5).card) := by
  classical
  intro X P hp _ A E R U I hA hE hR hU hMask cnt V
  let M := range (X+1)
  let F := fun r => M.filter (fun n => n % P = r)
  let point := fun (r q : ℕ) => r+P*q
  let J := fun r => I.image (point r)
  let used := A.image (fun n => n % P)
  let entry := fun r q => bit E (point r q)
  have inj (r : ℕ) : Function.Injective (point r) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)
  have subJ (r : ℕ) (hr : r ∈ range P) : J r ⊆ F r := by
    intro n hn
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
    have hlt := (mem_Ico.mp hq).2
    have hm := (Nat.le_div_iff_mul_le hp).mp (show q+1 ≤ X/P from hlt)
    rw [Nat.succ_mul, Nat.mul_comm q P] at hm
    have hr' := mem_range.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr (by change r+P*q < X+1; omega),by simp [point,Nat.mod_eq_of_lt hr']⟩
  have edge (r : ℕ) (hr : r ∈ range P) : ((F r \ J r).card:ℝ) ≤ 2 := by
    have sub : F r \ J r ⊆ {r, point r (X/P)} := by
      intro n hn
      obtain ⟨hf,hj⟩ := mem_sdiff.mp hn
      obtain ⟨hnX,hnr⟩ := mem_filter.mp hf
      have hnX' : n ≤ X := Nat.lt_succ_iff.mp (mem_range.mp hnX)
      have rep : point r (n/P) = n := hnr ▸ Nat.mod_add_div n P
      have hq : n/P ≤ X/P := Nat.div_le_div_right hnX'
      by_cases hi : n/P ∈ I
      · exact (hj (mem_image.mpr ⟨n/P,hi,rep⟩)).elim
      · have either : n/P = 0 ∨ n/P = X/P := by
          by_cases hz : n/P = 0
          · exact Or.inl hz
          · exact Or.inr (le_antisymm hq (le_of_not_gt (fun lt => hi (mem_Ico.mpr ⟨Nat.pos_of_ne_zero hz,lt⟩))))
        rcases either with h0|hEnd
        · have hk : n=r := by simpa [point,h0] using rep.symm
          simp [hk]
        · exact mem_insert_of_mem (mem_singleton.mpr (by simpa [hEnd] using rep.symm))
    exact_mod_cast (card_le_card sub).trans (card_le_two (a:=r) (b:=point r (X/P)))
  have inter (B : Finset ℕ) (hb : B ⊆ M) (r : ℕ) :
      F r ∩ B = B.filter (fun n => n % P = r) := by
    ext n
    simp only [F,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hb h.1,h.2⟩,h.1⟩⟩
  have whole (r : ℕ) : center (F r) (bit A) (bit E) =
      cnt (A ∩ E) r - cnt A r*(cnt E r/cnt M r) := by
    simp only [center,bit_prod,bit_sum,inter A hA,inter E hE,inter (A ∩ E) (fun n hn => hA (mem_inter.mp hn).1)]
    change _ - _*_/_ = _ - _*(_/_)
    rw [mul_div_assoc]
  have totalHits : (∑ r ∈ range P,cnt (A ∩ E) r) = ((A ∩ E).card:ℝ) := by
    dsimp only [cnt]
    rw [← Nat.cast_sum]
    exact_mod_cast (card_eq_sum_card_fiberwise (f:=fun n => n % P)
      (fun n (_ : n ∈ A ∩ E) => mem_range.mpr (Nat.mod_lt _ hp))).symm
  have agg : (∑ r ∈ range P,center (F r) (bit A) (bit E)) =
      ((A ∩ E).card:ℝ) - ∑ r ∈ range P,cnt A r*(cnt E r/cnt M r) := by
    simp_rw [whole]
    rw [sum_sub_distrib,totalHits]
  have cmp (r : ℕ) (hr : r ∈ range P) : center (F r) (bit A) (bit E) ≤
      center (J r) (bit A) (bit E) + (if r ∈ used then (2:ℝ) else 0) := by
    by_cases hu : r ∈ used
    · rw [ite_eq_left hu]
      exact (compare_cells _ _ (subJ r hr) _ _ (bit_bounds A) (bit_bounds E)).trans
        (add_le_add le_rfl (edge r hr))
    · have hz (n : ℕ) (hn : n ∈ F r) : n ∉ A :=
        fun h => hu (mem_image.mpr ⟨n,h,(mem_filter.mp hn).2⟩)
      rw [center_zero _ _ _ hz,center_zero _ _ _ (fun n hn => hz n (subJ r hr hn)),ite_eq_right hu,add_zero]
  have inner (r : ℕ) (hr : r ∈ range P) : center (J r) (bit A) (bit E) =
      if r ∈ R then (∑ q ∈ U, entry r q) - ((U.card:ℝ)/I.card)*(∑ q ∈ I,entry r q) else 0 := by
    have transfer (g : ℕ → ℝ) : (∑ n ∈ J r,g n) = ∑ q ∈ I,g (point r q) := sum_image (inj r).injOn
    have hsize : (J r).card = I.card := card_image_of_injective _ (inj r)
    have hbit (q : ℕ) (hq : q ∈ I) : bit A (point r q) = if r ∈ R ∧ q ∈ U then 1 else 0 := by
      simp only [bit,point,hMask r hr q hq]
    rw [center,hsize,transfer,transfer,transfer]
    by_cases h : r ∈ R
    · rw [ite_eq_left h]
      have h1 : (∑ q ∈ I,bit A (point r q)) = (U.card:ℝ) := by
        calc
          _ = ∑ q ∈ I,bit U q := sum_congr rfl fun q hq => by rw [hbit q hq]; simp [h,bit]
          _ = _ := by rw [bit_sum,inter_eq_right.mpr hU]
      have h2 : (∑ q ∈ I,bit A (point r q)*bit E (point r q)) = ∑ q ∈ U,entry r q := by
        calc
          _ = ∑ q ∈ I, if q ∈ U then entry r q else 0 := by
            apply sum_congr rfl
            intro q hq
            rw [hbit q hq]
            by_cases hqU : q ∈ U <;> simp [h,hqU,entry]
          _ = _ := by rw [sum_ite_mem,inter_eq_right.mpr hU]
      rw [h1,h2]
      dsimp only [entry]
      ring
    · have h1 := sum_eq_zero (s:=I) (fun q hq => show bit A (point r q) = 0 by simp [hbit q hq,h])
      have h2 := sum_eq_zero (s:=I) (fun q hq => show bit A (point r q)*bit E (point r q) = 0 by simp [hbit q hq,h])
      simp only [h1,h2,zero_mul,zero_div,sub_zero,ite_eq_right h]
  have transposed (S : Finset ℕ) : (∑ r ∈ R,∑ q ∈ S,entry r q) = ∑ q ∈ S,V q := by
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    simp [entry,bit,V,sum_boole,point]
  have sumInner : (∑ r ∈ range P,center (J r) (bit A) (bit E)) =
      (∑ q ∈ U,V q) - ((U.card:ℝ)/I.card)*(∑ q ∈ I,V q) := by
    rw [sum_congr rfl inner,sum_ite_mem,inter_eq_right.mpr hR,sum_sub_distrib,
      ← mul_sum,transposed U,transposed I]
  have hused : used ⊆ range P := by
    intro r hr
    obtain ⟨n,_,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt n hp)
  have errors : (∑ r ∈ range P,if r ∈ used then (2:ℝ) else 0) = 2*(used.card:ℝ) := by
    rw [sum_ite_mem,inter_eq_right.mpr hused,sum_const,nsmul_eq_mul,mul_comm]
  have bound := sum_le_sum cmp
  rw [agg,sum_add_distrib,sumInner,errors] at bound
  exact bound
