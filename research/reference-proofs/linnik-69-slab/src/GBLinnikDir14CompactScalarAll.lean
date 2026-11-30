import GBLinnikDir14CompactScalars
open MeasureTheory Set
namespace GBLinnikDir14.Compact
open GBLinnikDir14
open GBLinnikPolygon.Batch
theorem allScalarChecked (i : Fin 104) : allGood i ∧ allCovered i := by
  by_cases h : i.val<4
  · have a := scalarBlock00 ⟨i.val-0,by omega⟩
    have he : (⟨0+(i.val-0),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<8
  · have a := scalarBlock01 ⟨i.val-4,by omega⟩
    have he : (⟨4+(i.val-4),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<12
  · have a := scalarBlock02 ⟨i.val-8,by omega⟩
    have he : (⟨8+(i.val-8),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<16
  · have a := scalarBlock03 ⟨i.val-12,by omega⟩
    have he : (⟨12+(i.val-12),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<20
  · have a := scalarBlock04 ⟨i.val-16,by omega⟩
    have he : (⟨16+(i.val-16),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<24
  · have a := scalarBlock05 ⟨i.val-20,by omega⟩
    have he : (⟨20+(i.val-20),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<28
  · have a := scalarBlock06 ⟨i.val-24,by omega⟩
    have he : (⟨24+(i.val-24),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<32
  · have a := scalarBlock07 ⟨i.val-28,by omega⟩
    have he : (⟨28+(i.val-28),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<36
  · have a := scalarBlock08 ⟨i.val-32,by omega⟩
    have he : (⟨32+(i.val-32),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<40
  · have a := scalarBlock09 ⟨i.val-36,by omega⟩
    have he : (⟨36+(i.val-36),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<44
  · have a := scalarBlock10 ⟨i.val-40,by omega⟩
    have he : (⟨40+(i.val-40),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<48
  · have a := scalarBlock11 ⟨i.val-44,by omega⟩
    have he : (⟨44+(i.val-44),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<52
  · have a := scalarBlock12 ⟨i.val-48,by omega⟩
    have he : (⟨48+(i.val-48),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<56
  · have a := scalarBlock13 ⟨i.val-52,by omega⟩
    have he : (⟨52+(i.val-52),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<60
  · have a := scalarBlock14 ⟨i.val-56,by omega⟩
    have he : (⟨56+(i.val-56),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<64
  · have a := scalarBlock15 ⟨i.val-60,by omega⟩
    have he : (⟨60+(i.val-60),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<68
  · have a := scalarBlock16 ⟨i.val-64,by omega⟩
    have he : (⟨64+(i.val-64),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<72
  · have a := scalarBlock17 ⟨i.val-68,by omega⟩
    have he : (⟨68+(i.val-68),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<76
  · have a := scalarBlock18 ⟨i.val-72,by omega⟩
    have he : (⟨72+(i.val-72),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<80
  · have a := scalarBlock19 ⟨i.val-76,by omega⟩
    have he : (⟨76+(i.val-76),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<84
  · have a := scalarBlock20 ⟨i.val-80,by omega⟩
    have he : (⟨80+(i.val-80),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<88
  · have a := scalarBlock21 ⟨i.val-84,by omega⟩
    have he : (⟨84+(i.val-84),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<92
  · have a := scalarBlock22 ⟨i.val-88,by omega⟩
    have he : (⟨88+(i.val-88),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<96
  · have a := scalarBlock23 ⟨i.val-92,by omega⟩
    have he : (⟨92+(i.val-92),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  by_cases h : i.val<100
  · have a := scalarBlock24 ⟨i.val-96,by omega⟩
    have he : (⟨96+(i.val-96),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
    rwa [he] at a
  have a := scalarBlock25 ⟨i.val-100,by omega⟩
  have he : (⟨100+(i.val-100),by omega⟩ : Fin 104)=i := Fin.ext (by dsimp; omega)
  rwa [he] at a
theorem all_dir14_from_moments (N : ℕ) (i : Fin 104)
    (hK : 5≤tableK i) (hL : GBLinnikSlabs.slab N=tableK i) (A : ℝ) (M : Set ℝ) (hM : MeasurableSet M)
    (hMom : ∀ q : Fin 4, ∫ x in (0:ℝ)..1, GBLinnikTransfer.orbitProduct (oscillators (tableK i) (T q)) x ≤ U q (tableK i))
    (j : Fin (certifiedAt i).layers.size) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certifiedAt i).layers[j.val]! d)).toReal ≤
      (epsilon i j.val:ℝ)*probabilityWeight d :=
  all_dir14_from_moments_generic N i hK hL A M hM (allScalarChecked i).1 (allScalarChecked i).2 hMom j
end GBLinnikDir14.Compact
#print axioms GBLinnikDir14.Compact.all_dir14_from_moments
