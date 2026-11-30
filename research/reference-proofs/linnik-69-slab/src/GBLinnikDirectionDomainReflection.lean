import GBLinnikOverlayFinalGateway
import GBLinnikOddCirclePeriod

open Set MeasureTheory
noncomputable section
namespace GBLinnikDirectionDomainReflection
open LinnikMajorIndex GBLinnikDyadicShift GBLinnikTransfer

theorem center_compl {Q : ℕ} {i : (ℕ × ℕ) × Bool} (hi : i∈indices Q)
    (hp : 0<LinnikMajorIndex.center i) : ∃ j∈indices Q, LinnikMajorIndex.center j = 1-LinnikMajorIndex.center i := by
  rcases i with ⟨⟨q,a⟩,b⟩
  obtain ⟨hq,ho,ha,hc⟩ := mem_indices.mp hi
  change Odd q at ho
  change a<q at ha
  change a.Coprime q at hc
  by_cases hz : a=0
  · subst a
    have hq1 : q=1 := by simpa using hc
    subst q
    cases b
    · norm_num [LinnikMajorIndex.center,base] at hp
    · refine ⟨((1,0),true),hi,?_⟩
      norm_num [LinnikMajorIndex.center,twin,base]
  · have hqp : (0:ℚ)<q := by exact_mod_cast ho.pos
    have hc' : (q-a).Coprime q := by
      unfold Nat.Coprime at hc ⊢
      rw [Nat.gcd_self_sub_left ha.le]
      exact hc
    refine ⟨((q,q-a),b),mem_indices.mpr ⟨hq,ho,by dsimp; omega,hc'⟩,?_⟩
    have hb : base (q,q-a)=1-base (q,a) := by
      simp only [base,Nat.cast_sub ha.le]
      rw [sub_div,div_self hqp.ne']
    change (if b then twin (base (q,q-a)) else base (q,q-a)) =
      1-(if b then twin (base (q,a)) else base (q,a))
    rw [hb]
    cases b
    · simp
    · change twin (1-base (q,a)) = 1-twin (base (q,a))
      have hn : base (q,a) ≠ 1/2 := by
        intro he
        have ht : (2:ℚ)*(a:ℚ)=q := by
          unfold base at he
          field_simp at he
          linarith
        have hk : 2*a=q := by exact_mod_cast ht
        obtain ⟨m,hm⟩ := ho
        omega
      unfold twin
      rcases lt_or_gt_of_ne hn with hh | hh
      · rw [if_neg (by linarith),if_pos hh]; ring
      · rw [if_pos (by linarith),if_neg (by linarith)]; ring

theorem avoid_boundaries (Q : ℕ) (L : ℝ) :
    ∀ᵐ x : ℝ ∂volume, x≠L ∧ x≠1-L ∧
      ∀ i∈indices Q, x≠(LinnikMajorIndex.center i:ℝ)-L ∧ x≠(LinnikMajorIndex.center i:ℝ)+L := by
  have hn (t : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ t := by rw [ae_iff]; simp
  have haux (i : (ℕ × ℕ) × Bool) : ∀ᵐ x : ℝ ∂volume,
      x≠(LinnikMajorIndex.center i:ℝ)-L ∧ x≠(LinnikMajorIndex.center i:ℝ)+L := by
    filter_upwards [hn ((LinnikMajorIndex.center i:ℝ)-L),hn ((LinnikMajorIndex.center i:ℝ)+L)] with x h1 h2
    exact ⟨h1,h2⟩
  have hall : ∀ᵐ x : ℝ ∂volume, ∀ i, x≠(LinnikMajorIndex.center i:ℝ)-L ∧ x≠(LinnikMajorIndex.center i:ℝ)+L := ae_all_iff.mpr haux
  filter_upwards [hn L,hn (1-L),hall] with x h1 h2 h3
  exact ⟨h1,h2,fun i _ => h3 i⟩

theorem shifted_minor (Q : ℕ) (L : ℝ) (hQ : 1≤Q) (hL : 0≤L) :
    Ioc (-L) (1-L) \ major Q L = Ioc L (1-L) \ major Q L := by
  obtain ⟨hz,_,he,_⟩ := zero_and_half_in_indices hQ
  have hm : Ioc (-L) L ⊆ major Q L := by
    have hh0 : (LinnikMajorIndex.center ((1,0),false):ℝ)=0 := by exact_mod_cast he
    intro t ht
    refine mem_iUnion.mpr ⟨((1,0),false),mem_iUnion.mpr ⟨hz,?_⟩⟩
    simpa [arc,hh0] using ht
  ext x
  simp only [mem_sdiff,mem_Ioc]
  constructor
  · rintro ⟨⟨ha,hb⟩,hn⟩
    exact ⟨⟨not_le.mp (fun hc => hn (hm ⟨ha,hc⟩)),hb⟩,hn⟩
  · rintro ⟨⟨ha,hb⟩,hn⟩
    exact ⟨⟨by linarith, hb⟩,hn⟩


theorem major_reflect {Q : ℕ} {L x : ℝ} (hx : x∈Ioo L (1-L))
    (he : ∀ i∈indices Q, x≠(LinnikMajorIndex.center i:ℝ)-L ∧ x≠(LinnikMajorIndex.center i:ℝ)+L) :
    (1-x∈major Q L) ↔ x∈major Q L := by
  simp only [major,mem_iUnion]
  constructor
  · rintro ⟨i,hi,hm⟩
    have hi0 : (0:ℝ)≤LinnikMajorIndex.center i := by exact_mod_cast (center_bounds hi).1
    have hpos : 0<LinnikMajorIndex.center i := by
      have hu : 1-x≤(LinnikMajorIndex.center i:ℝ)+L := hm.2
      have : (0:ℝ)<LinnikMajorIndex.center i := by linarith [hx.2]
      exact_mod_cast this
    obtain ⟨j,hj,hc⟩ := center_compl hi hpos
    have hcc : (LinnikMajorIndex.center j:ℝ)=1-(LinnikMajorIndex.center i:ℝ) := by exact_mod_cast hc
    refine ⟨j,hj,?_⟩
    have hl : (LinnikMajorIndex.center i:ℝ)-L<1-x := hm.1
    have hu : 1-x≤(LinnikMajorIndex.center i:ℝ)+L := hm.2
    change (LinnikMajorIndex.center j:ℝ)-L<x ∧ x≤(LinnikMajorIndex.center j:ℝ)+L
    exact ⟨lt_of_le_of_ne (by linarith) (Ne.symm (he j hj).1),by linarith⟩
  · rintro ⟨i,hi,hm⟩
    have hpos : 0<LinnikMajorIndex.center i := by
      have hu : x≤(LinnikMajorIndex.center i:ℝ)+L := hm.2
      have : (0:ℝ)<LinnikMajorIndex.center i := by linarith [hx.1]
      exact_mod_cast this
    obtain ⟨j,hj,hc⟩ := center_compl hi hpos
    have hcc : (LinnikMajorIndex.center j:ℝ)=1-(LinnikMajorIndex.center i:ℝ) := by exact_mod_cast hc
    refine ⟨j,hj,?_⟩
    have hl : (LinnikMajorIndex.center i:ℝ)-L<x := hm.1
    have hu : x<(LinnikMajorIndex.center i:ℝ)+L := lt_of_le_of_ne hm.2 (he i hi).2
    change (LinnikMajorIndex.center j:ℝ)-L<1-x ∧ 1-x≤(LinnikMajorIndex.center j:ℝ)+L
    exact ⟨by linarith,by linarith⟩

theorem minor_reflect (Q : ℕ) (L : ℝ) (hQ : 1≤Q) (hL : 0≤L) :
    ∀ᵐ x : ℝ ∂volume, (1-x∈Ioc (-L) (1-L) \ major Q L) ↔
      x∈Ioc (-L) (1-L) \ major Q L := by
  rw [shifted_minor Q L hQ hL]
  filter_upwards [avoid_boundaries Q L] with x hx
  have h1 : 1-x∈Ioc L (1-L) ↔ x∈Ioo L (1-L) := by
    simp only [mem_Ioc,mem_Ioo]
    constructor
    · rintro ⟨h0,h1⟩
      exact ⟨lt_of_le_of_ne (by linarith) (Ne.symm hx.1),by linarith⟩
    · rintro ⟨h0,h1⟩
      exact ⟨by linarith,by linarith⟩
  have h2 : x∈Ioc L (1-L) ↔ x∈Ioo L (1-L) := by
    simp only [mem_Ioc,mem_Ioo]
    exact ⟨fun h => ⟨h.1,lt_of_le_of_ne h.2 hx.2.1⟩,fun h => ⟨h.1,h.2.le⟩⟩
  simp only [mem_sdiff,h1,h2]
  by_cases hh : x∈Ioo L (1-L)
  · simp only [hh,true_and]
    exact (major_reflect hh hx.2.2).not
  · simp [hh]

theorem ae_fract_ne (k : ℕ) (r : ℝ) :
    ∀ᵐ x : ℝ ∂volume, Int.fract ((2:ℝ)^k*x) ≠ r := by
  have hn (z : ℤ) : ∀ᵐ x : ℝ ∂volume, x ≠ (r+z)/(2:ℝ)^k := by rw [ae_iff]; simp
  filter_upwards [ae_all_iff.mpr hn] with x hx
  intro he
  apply hx ⌊(2:ℝ)^k*x⌋
  rw [Int.fract] at he
  apply (eq_div_iff (by positivity : (2:ℝ)^k≠0)).mpr
  linarith [show x*(2:ℝ)^k = (2:ℝ)^k*x by ring]

theorem bad_reflect (K M : ℕ) :
    ∀ᵐ x : ℝ ∂volume, bad K M (1-x) ↔ bad K M x := by
  let c := 1/(2:ℝ)^M
  have aux (k : ℕ) : ∀ᵐ x : ℝ ∂volume,
      Int.fract ((2:ℝ)^k*x) ≠ c ∧ Int.fract ((2:ℝ)^k*x) ≠ 1-c := by
    filter_upwards [ae_fract_ne k c,ae_fract_ne k (1-c)] with x hx hy
    exact ⟨hx,hy⟩
  filter_upwards [ae_all_iff.mpr aux] with x hx
  have he (k : ℕ) :
      extremeCylinder M (Int.fract ((2:ℝ)^k*(1-x))) ↔
        extremeCylinder M (Int.fract ((2:ℝ)^k*x)) := by
    have Eq : (2:ℝ)^k*(1-x) = -((2:ℝ)^k*x) + (((2:ℤ)^k:ℤ):ℝ) := by push_cast; ring
    rw [Eq,Int.fract_add_intCast]
    by_cases hz : Int.fract ((2:ℝ)^k*x)=0
    · rw [hz,Int.fract_neg_eq_zero.mpr hz]
    · rw [Int.fract_neg hz]
      have h0 := Int.fract_nonneg ((2:ℝ)^k*x)
      have h1 := Int.fract_lt_one ((2:ℝ)^k*x)
      have hp : 0 < Int.fract ((2:ℝ)^k*x) := lt_of_le_of_ne h0 (Ne.symm hz)
      rw [extremeCylinder_iff M _ (by linarith) (by linarith),extremeCylinder_iff M _ h0 h1]
      change (_ < c ∨ 1-c ≤ _) ↔ (_ < c ∨ 1-c ≤ _)
      have hn := hx k
      constructor <;> rintro (h|h)
      · right; linarith
      · left; exact lt_of_le_of_ne (by linarith) hn.1
      · right; linarith
      · left
        have hj := lt_of_le_of_ne h (Ne.symm hn.2)
        linarith
  unfold bad
  simp only [he]

theorem actual (N : ℕ) (p : GBLinnikTableArithmetic.Record × GBLinnikMajorAnalyticCompactEndpointCaps.Item)
    (hQ : 1≤GBLinnikMajorAnalyticCompactRowsCharge.exactQ p.2 N)
    (hL : 0≤GBLinnikMajorAnalyticCompactRowsCharge.exactDelta p.2 N/(N:ℝ)) :
    let Q := GBLinnikMajorAnalyticCompactRowsCharge.exactQ p.2 N
    let L := GBLinnikMajorAnalyticCompactRowsCharge.exactDelta p.2 N/(N:ℝ)
    let E := Ioc (-L) (1-L) \ (major Q L ∪ GBLinnikDyadicOverlayGate.cellOmitted N p)
    ∀ᵐ x : ℝ ∂volume, (1-x∈E) ↔ x∈E := by
  intro Q L E
  have hd := minor_reflect Q L hQ hL
  unfold E GBLinnikDyadicOverlayGate.cellOmitted
  split
  · simpa using hd
  · rename_i a ha
    have hb := bad_reflect (GBLinnikDyadicPaddedCaps.count a.L) (GBLinnikDyadicFinalCharge.bits a.L)
    filter_upwards [hd,hb] with x hx hxb
    unfold omitted
    change (1-x∈Ioc (-L) (1-L) \ _) ↔ x∈Ioc (-L) (1-L) \ _
    simp only [mem_sdiff,mem_union,mem_inter_iff,mem_setOf_eq] at hx ⊢
    tauto

#print axioms actual

open GBLinnikOverlayFinalGateway GBLinnikRootPolygonBridge GBLinnikTableArithmetic
open GBLinnikPolygon.Batch GBLinnikTable
open GBLinnikTableInterface GBLinnikMajorAnalyticCompactRowsCharge GBLinnikRevisedBudget

theorem actual_for_cell {N : ℕ} {c : Cell} (hc : admissibleCell N c) :
    let p := pairAt (archiveIndex c hc.1)
    let L := exactDelta p.2 N/(N:ℝ)
    ∀ᵐ x : ℝ ∂volume, (1-x∈Ioc (-L) (1-L) \ excluded N p) ↔
      x∈Ioc (-L) (1-L) \ excluded N p := by
  intro p L
  obtain ⟨_,_,hlo,hhi⟩ := pairAt_keys hc
  have hi := (List.of_mem_zip (pairAt_mem (archiveIndex c hc.1))).2
  have ⟨h0,hq,_⟩ := exactQ_bounds p.2 hi hlo hhi
  have ⟨hL,_,_,_⟩ := exact_radius_scales p.2 hi hlo hhi
  exact actual N p (by omega) hL

#print axioms actual_for_cell
end GBLinnikDirectionDomainReflection
