import GBLinnikAngularExactRetained
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularMomentHistogram

theorem support_mono (q : ℕ) : Monotone (fun K => support K q) := by
  intro a b hab
  exact image_subset_image (range_mono hab)

theorem residue_extend {q i j : ℕ} (h : residue q i=residue q j) (l : ℕ) :
    residue q (i+l)=residue q (j+l) := by
  unfold residue at h ⊢
  rw [show i+l+1=i+1+l by omega,show j+l+1=j+1+l by omega,
    pow_add (2:ℕ) (i+1) l,pow_add (2:ℕ) (j+1) l]
  calc
    _ = ((2^(i+1)%q)*(2^l%q))%q := Nat.mul_mod _ _ _
    _ = ((2^(j+1)%q)*(2^l%q))%q := by rw [h]
    _ = _ := (Nat.mul_mod _ _ _).symm

theorem extend_repeat {q i j : ℕ} (hi : i<j) (hj : j<17) (he : residue q i=residue q j) (n : ℕ) :
    residue q n ∈ support 17 q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<17
    · exact mem_image_of_mem _ (mem_range.mpr hn)
    · let m := n-j
      have hn' : n=j+m := by unfold m; omega
      have hm : i+m<n := by omega
      rw [hn',←residue_extend he m]
      exact ih (i+m) hm

theorem short_support_eq (q : ℕ) (h : (support 17 q).card≤16) :
    support 71 q = support 17 q := by
  have hn : ¬Set.InjOn (residue q) (range 17 : Set ℕ) := by
    intro hI
    have he : (support 17 q).card=17 := by unfold support; rw [card_image_of_injOn hI,card_range]
    omega
  simp only [Set.InjOn,coe_range,Set.mem_Iio] at hn
  push_neg at hn
  obtain ⟨i,hi,j,hj,he,hn⟩ := hn
  apply le_antisymm
  · intro b hb
    obtain ⟨n,_,rfl⟩ := mem_image.mp hb
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · exact extend_repeat hlt hj he n
    · exact extend_repeat hgt hi he.symm n
  · exact support_mono q (by decide)

def retainFast (q : ℕ) : Prop := q≤70 ∨ (support 17 q).card≤16

instance (q : ℕ) : Decidable (retainFast q) := by unfold retainFast; infer_instance

theorem retain_iff_fast (q : ℕ) : retain q ↔ retainFast q := by
  unfold retain retainFast
  exact or_congr_right ⟨fun h => (card_le_card (support_mono q (by decide : 17≤71))).trans h,
    fun h => by rwa [short_support_eq q h]⟩

theorem trigSet_eq_fast (K : ℕ) :
    trigSet K = (cutSet (cutoffFor K)).filter retainFast := by
  ext q
  simp only [trigSet,mem_filter,retain_iff_fast]

end GBLinnikAngularExactRetained
