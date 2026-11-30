import GBLinnikAngularExactRetainedCorePureRotate
import GBLinnikAngularExactRetainedRecipe
import GBLinnikAngularExactRetainedCorePure
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularRotationFixed

local notation "Pcoeff" => GBLinnikAngularExactRetainedCorePure.coeff
local notation "Pres" => GBLinnikAngularExactRetainedCorePure.res
local notation "Pcheck" => GBLinnikAngularExactRetainedCorePure.coeffOk
local notation "Ptab" => GBLinnikAngularExactRetainedCorePure.okAll
local notation "PokAt" => GBLinnikAngularExactRetainedCorePure.okAt
local notation "Prad" => GBLinnikAngularExactRetainedCorePure.radOk
local notation "Pnum" => GBLinnikAngularExactRetainedCorePure.num
local notation "Pden" => GBLinnikAngularExactRetainedCorePure.den
local notation "Pxy" => GBLinnikAngularExactRetainedCorePure.xy
local notation "Praw" => GBLinnikAngularExactRetainedCorePure.raw

private theorem recipe_coeff_eq (K q b : ℕ) : Pcoeff K q b=coeff K q b := by
  unfold GBLinnikAngularExactRetainedCorePure.coeff coeff
  rw [sum_filter,←List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  rfl

private theorem recipe_fst_inj_of_map_nodup {L : List (ℕ×ℕ)} (h : (L.map Prod.fst).Nodup) :
    ∀ x∈L, ∀ y∈L, x.1=y.1 → x=y := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.map_cons,List.nodup_cons] at h
    intro x hx y hy he
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · rfl
    · exact False.elim (h.1 (he ▸ List.mem_map.mpr ⟨y,hy,rfl⟩))
    · exact False.elim (h.1 (he ▸ List.mem_map.mpr ⟨x,hx,rfl⟩))
    · exact ih h.2 x hx y hy he

private theorem recipe_coeff_helpers (K q : ℕ) (L : List (ℕ×ℕ)) (h : Pcheck K q L = true) :
    L.Nodup ∧ L.toFinset.image Prod.fst=support K q ∧
    Set.InjOn Prod.fst (L.toFinset : Set (ℕ×ℕ)) ∧ (∀ e∈L, e.2=coeff K q e.1) := by
  unfold GBLinnikAngularExactRetainedCorePure.coeffOk at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at h
  obtain ⟨⟨hN,hA⟩,hB⟩ := h
  refine ⟨hN.of_map, ?_, ?_, ?_⟩
  · ext b
    unfold support
    rw [←List.toFinset_range]
    simp only [mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨e,he,hab⟩
      have ht := (hB e he).1
      rw [hab] at ht
      exact List.mem_map.mp ht
    · rintro ⟨i,hi,hb⟩
      have ht := hA i hi
      rw [show Pres q i=residue q i from rfl,hb] at ht
      exact List.mem_map.mp ht
  · intro x hx y hy hxy
    exact recipe_fst_inj_of_map_nodup hN x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hxy
  · intro e he
    exact (hB e he).2.trans (recipe_coeff_eq K q e.1)


open GBLinnikAngularExactRetainedCorePure GBLinnikAngularMomentHistogram

private lemma recipeMods_eq : recipeMods.toFinset = coreSet := by decide +kernel
private lemma recipeMods_nodup : recipeMods.Nodup := by decide +kernel

private theorem datum (q : ℕ) (h : q∈coreSet) :
    0<q ∧ ∃ w, approx q=w ∧ rotationWith q w=recipeTab q ∧ q.totient=recipePhi q := by
  simp only [coreSet,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,_,eqRoot3,pureTab3,purePhi3⟩
  · exact ⟨by decide,_,eqRoot5,pureTab5,purePhi5⟩
  · exact ⟨by decide,_,eqRoot7,pureTab7,purePhi7⟩
  · exact ⟨by decide,_,eqRoot11,pureTab11,purePhi11⟩
  · exact ⟨by decide,_,eqRoot13,pureTab13,purePhi13⟩
  · exact ⟨by decide,_,eqRoot15,pureTab15,purePhi15⟩
  · exact ⟨by decide,_,eqRoot17,pureTab17,purePhi17⟩
  · exact ⟨by decide,_,eqRoot19,pureTab19,purePhi19⟩
  · exact ⟨by decide,_,eqRoot21,pureTab21,purePhi21⟩
  · exact ⟨by decide,_,eqRoot23,pureTab23,purePhi23⟩
  · exact ⟨by decide,_,eqRoot29,pureTab29,purePhi29⟩
  · exact ⟨by decide,_,eqRoot31,pureTab31,purePhi31⟩

private theorem recipe_pairNum (K d q : ℕ) :
    pairRange (recipeTab q) K d q (recipeCoeff K q) 0 q=recipeNum K d q := by
  unfold pairRange recipeNum
  rw [List.range_eq_range']
  rfl

private theorem recipe_q_cap {K d cap : ℕ} (hK : 4≤K) (hd : d≤12)
    (hR : recipeCheck K d cap) (q : ℕ) (hq : q∈coreSet) :
    qCharge K d q ≤ (recipeCap K d q:ℚ)/10^12 := by
  obtain ⟨hp,w,hw,ht,hf⟩ := datum q hq
  have hm : q∈recipeMods := List.mem_toFinset.mp (recipeMods_eq.symm ▸ hq)
  let L := recipeCoeff K q
  have hX : coeffOk K q L = true := List.all_eq_true.mp hR.1 q hm
  obtain ⟨hL,hB,hI,hW⟩ := recipe_coeff_helpers K q L hX
  apply list_charge_cap hw ht L hK hd hp hL hB hI hW
  have hx : chargeDen K q = Pden K (recipePhi q) := by
    unfold chargeDen GBLinnikAngularExactRetainedCorePure.den
    rw [hf]
    rfl
  dsimp only [L]
  rw [recipe_pairNum,hx]
  apply ceilingRatio_mul
  have hf' := Nat.totient_pos.mpr hp
  rw [hf] at hf'
  unfold GBLinnikAngularExactRetainedCorePure.den GBLinnikAngularExactRetainedCorePure.denA
    GBLinnikAngularExactRetainedCorePure.denom
  have hk' : 0<K-2 := by omega
  have hs : 0<GBLinnikAngularExactRetainedCorePure.sh := by decide
  positivity

theorem actual_trig_recipe {N K d C : ℕ}
    (hN : 10^20≤N) (hK : 4≤K) (hd : d≤10)
    (hC : (2:ℝ)^K ≤ (101/800)*(N:ℝ))
    (hR : recipeCheck K d C) (hB : (C:ℚ)/10^12≤trigQ31 K d) :
    (∑ q∈trigSet31 K, actualQ N K d q) ≤ (trigQ31 K d:ℝ) := by
  rw [coreSet_31]
  refine core_actual_from_caps hN hK hd hC (fun q => (recipeCap K d q:ℚ)/10^12) _ ?_ ?_
  · exact recipe_q_cap hK (hd.trans (by decide)) hR
  · rw [←sum_div,←Nat.cast_sum,←recipeMods_eq,List.sum_toFinset _ recipeMods_nodup]
    change (recipeTotal K d:ℚ)/10^12 ≤ trigQ31 K d
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hR.2) (by positivity)).trans hB

end GBLinnikAngularExactRetained
#print axioms GBLinnikAngularExactRetained.actual_trig_recipe
