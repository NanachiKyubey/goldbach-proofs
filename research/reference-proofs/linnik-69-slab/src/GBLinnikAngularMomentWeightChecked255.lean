import GBLinnikAngularMomentAnchorList
import GBLinnikAngularMomentQ31Moduli255
import GBLinnikAngularMomentWeightData255
open Finset
namespace GBLinnikAngularMomentHistogram
open GBLinnikAngularMomentPure
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem eqWeight255B00 :
    weightsList q31Set255 255 commonDen255 (List.range' 0 12) = weights255B00 := by
  decide +kernel
private theorem eqWeight255B01 :
    weightsList q31Set255 255 commonDen255 (List.range' 12 12) = weights255B01 := by
  decide +kernel
private theorem eqWeight255B02 :
    weightsList q31Set255 255 commonDen255 (List.range' 24 12) = weights255B02 := by
  decide +kernel
private theorem eqWeight255B03 :
    weightsList q31Set255 255 commonDen255 (List.range' 36 12) = weights255B03 := by
  decide +kernel
private theorem eqWeight255B04 :
    weightsList q31Set255 255 commonDen255 (List.range' 48 12) = weights255B04 := by
  decide +kernel
private theorem eqWeight255B05 :
    weightsList q31Set255 255 commonDen255 (List.range' 60 12) = weights255B05 := by
  decide +kernel
private theorem eqWeight255B06 :
    weightsList q31Set255 255 commonDen255 (List.range' 72 12) = weights255B06 := by
  decide +kernel
private theorem eqWeight255B07 :
    weightsList q31Set255 255 commonDen255 (List.range' 84 12) = weights255B07 := by
  decide +kernel
private theorem eqWeight255B08 :
    weightsList q31Set255 255 commonDen255 (List.range' 96 12) = weights255B08 := by
  decide +kernel
private theorem eqWeight255B09 :
    weightsList q31Set255 255 commonDen255 (List.range' 108 12) = weights255B09 := by
  decide +kernel
private theorem eqWeight255B10 :
    weightsList q31Set255 255 commonDen255 (List.range' 120 12) = weights255B10 := by
  decide +kernel
private theorem eqWeight255B11 :
    weightsList q31Set255 255 commonDen255 (List.range' 132 12) = weights255B11 := by
  decide +kernel
private theorem eqWeight255B12 :
    weightsList q31Set255 255 commonDen255 (List.range' 144 12) = weights255B12 := by
  decide +kernel
private theorem eqWeight255B13 :
    weightsList q31Set255 255 commonDen255 (List.range' 156 12) = weights255B13 := by
  decide +kernel
private theorem eqWeight255B14 :
    weightsList q31Set255 255 commonDen255 (List.range' 168 12) = weights255B14 := by
  decide +kernel
private theorem eqWeight255B15 :
    weightsList q31Set255 255 commonDen255 (List.range' 180 12) = weights255B15 := by
  decide +kernel
private theorem eqWeight255B16 :
    weightsList q31Set255 255 commonDen255 (List.range' 192 12) = weights255B16 := by
  decide +kernel
private theorem eqWeight255B17 :
    weightsList q31Set255 255 commonDen255 (List.range' 204 12) = weights255B17 := by
  decide +kernel
private theorem eqWeight255B18 :
    weightsList q31Set255 255 commonDen255 (List.range' 216 12) = weights255B18 := by
  decide +kernel
private theorem eqWeight255B19 :
    weightsList q31Set255 255 commonDen255 (List.range' 228 12) = weights255B19 := by
  decide +kernel
private theorem eqWeight255B20 :
    weightsList q31Set255 255 commonDen255 (List.range' 240 12) = weights255B20 := by
  decide +kernel
private theorem eqWeight255B21 :
    weightsList q31Set255 255 commonDen255 (List.range' 252 4) = weights255B21 := by
  decide +kernel
theorem allWeight255 :
    weightsList q31Set255 255 commonDen255 (List.range (255+1)) = weights255 := by
  have h : List.range (255+1) = List.range' 0 12 ++ List.range' 12 12 ++ List.range' 24 12 ++ List.range' 36 12 ++ List.range' 48 12 ++ List.range' 60 12 ++ List.range' 72 12 ++ List.range' 84 12 ++ List.range' 96 12 ++ List.range' 108 12 ++ List.range' 120 12 ++ List.range' 132 12 ++ List.range' 144 12 ++ List.range' 156 12 ++ List.range' 168 12 ++ List.range' 180 12 ++ List.range' 192 12 ++ List.range' 204 12 ++ List.range' 216 12 ++ List.range' 228 12 ++ List.range' 240 12 ++ List.range' 252 4 := by rfl
  rw [h]
  simp only [weightsList_append,eqWeight255B00,eqWeight255B01,eqWeight255B02,eqWeight255B03,eqWeight255B04,eqWeight255B05,eqWeight255B06,eqWeight255B07,eqWeight255B08,eqWeight255B09,eqWeight255B10,eqWeight255B11,eqWeight255B12,eqWeight255B13,eqWeight255B14,eqWeight255B15,eqWeight255B16,eqWeight255B17,eqWeight255B18,eqWeight255B19,eqWeight255B20,eqWeight255B21]
  all_goals rfl
end GBLinnikAngularMomentHistogram
