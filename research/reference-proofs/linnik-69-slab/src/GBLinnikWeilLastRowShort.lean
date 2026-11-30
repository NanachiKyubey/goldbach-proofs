import GBLinnikWeilLastRowNat8
import GBLinnikWeilLastRowNat9
import GBLinnikWeilLastRowNat10
import GBLinnikWeilLastRowNat11
import GBLinnikWeilLastRowNat12
import GBLinnikWeilLastRowNat13
import GBLinnikWeilLastRowNat14
import GBLinnikWeilLastRowNat15
import GBLinnikWeilLastRowNat16
import GBLinnikWeilLastRowNat17
import GBLinnikWeilLastRowNat19
import GBLinnikWeilLastRowNat20
import GBLinnikWeilLastRowNat21
import GBLinnikWeilLastRowNat22
import GBLinnikWeilLastRowNat23
import GBLinnikWeilLastRowNat24
import GBLinnikWeilLastRowNat25
import GBLinnikWeilLastRowNat26
import GBLinnikWeilLastRowNat27
import GBLinnikWeilLastRowNat28
import GBLinnikWeilLastRowNat29
import GBLinnikWeilLastRowNat30
import GBLinnikWeilLastRowNat31
import GBLinnikWeilLastRowNat32
import GBLinnikWeilLastRowNat33
import GBLinnikWeilLastRowNat34
import GBLinnikWeilLastRowNat35
import GBLinnikWeilLastRowNat36
import GBLinnikWeilLastRowNat37
import GBLinnikWeilLastRowNat38
import GBLinnikWeilLastRowNat39
import GBLinnikWeilLastRowNat40
import GBLinnikWeilLastRowNat41
import GBLinnikWeilLastRowNat42
import GBLinnikWeilLastRowNat43
import GBLinnikWeilLastRowNat44
import GBLinnikWeilLastRowNat45
import GBLinnikWeilLastRowNat46
import GBLinnikWeilLastRowNat47
import GBLinnikWeilLastRowNat48
import GBLinnikWeilLastRowNat49
import GBLinnikWeilLastRowNat50
import GBLinnikWeilLastRowNat51
import GBLinnikWeilLastRowNat52
import GBLinnikWeilLastRowNat53
import GBLinnikWeilLastRowNat54
import GBLinnikWeilLastRowFastPreview
import GBLinnikWeilLastRowFastBlock0
import GBLinnikWeilLastRowFastBlock1
import GBLinnikWeilLastRowCover
import GBLinnikWeilUniversalTail
open Set GBLinnikWeilLastRowFast GBLinnikWeilCentralGrid GBLinnikWeilLastTrial
namespace GBLinnikWeilLastRowNat
theorem short_rows (k : ℕ) (h : k < 55) : rowOK k := by
  interval_cases k
  · exact verified_row_0
  · exact verified_row_1
  · exact verified_row_2
  · exact verified_row_3
  · exact verified_row_4
  · exact verified_row_5
  · exact verified_row_6
  · exact verified_row_7
  · exact (rowNat_eq 8).mp row_8
  · exact (rowNat_eq 9).mp row_9
  · exact (rowNat_eq 10).mp row_10
  · exact (rowNat_eq 11).mp row_11
  · exact (rowNat_eq 12).mp row_12
  · exact (rowNat_eq 13).mp row_13
  · exact (rowNat_eq 14).mp row_14
  · exact (rowNat_eq 15).mp row_15
  · exact (rowNat_eq 16).mp row_16
  · exact (rowNat_eq 17).mp row_17
  · exact sample18
  · exact (rowNat_eq 19).mp row_19
  · exact (rowNat_eq 20).mp row_20
  · exact (rowNat_eq 21).mp row_21
  · exact (rowNat_eq 22).mp row_22
  · exact (rowNat_eq 23).mp row_23
  · exact (rowNat_eq 24).mp row_24
  · exact (rowNat_eq 25).mp row_25
  · exact (rowNat_eq 26).mp row_26
  · exact (rowNat_eq 27).mp row_27
  · exact (rowNat_eq 28).mp row_28
  · exact (rowNat_eq 29).mp row_29
  · exact (rowNat_eq 30).mp row_30
  · exact (rowNat_eq 31).mp row_31
  · exact (rowNat_eq 32).mp row_32
  · exact (rowNat_eq 33).mp row_33
  · exact (rowNat_eq 34).mp row_34
  · exact (rowNat_eq 35).mp row_35
  · exact (rowNat_eq 36).mp row_36
  · exact (rowNat_eq 37).mp row_37
  · exact (rowNat_eq 38).mp row_38
  · exact (rowNat_eq 39).mp row_39
  · exact (rowNat_eq 40).mp row_40
  · exact (rowNat_eq 41).mp row_41
  · exact (rowNat_eq 42).mp row_42
  · exact (rowNat_eq 43).mp row_43
  · exact (rowNat_eq 44).mp row_44
  · exact (rowNat_eq 45).mp row_45
  · exact (rowNat_eq 46).mp row_46
  · exact (rowNat_eq 47).mp row_47
  · exact (rowNat_eq 48).mp row_48
  · exact (rowNat_eq 49).mp row_49
  · exact (rowNat_eq 50).mp row_50
  · exact (rowNat_eq 51).mp row_51
  · exact (rowNat_eq 52).mp row_52
  · exact (rowNat_eq 53).mp row_53
  · exact (rowNat_eq 54).mp row_54

theorem majorant (t : ℝ) : G (U:ℝ) t ≤ (14/100:ℝ)*W t + (517/500:ℝ)*conv (U:ℝ) t := by
  apply GBLinnikWeilUniversalTail.global_from_short_band
    (by norm_num [U]) (by norm_num) (by norm_num) (by norm_num) _ t
  intro z hz
  by_cases h : z < 31/10
  · have hz' : z ∈ Icc (0:ℝ) 4 := ⟨hz.1, by linarith⟩
    obtain ⟨k,hk,ht⟩ := GBLinnikWeilLastRow.grid_cover hz'
    have hk' : k < 55 := by
      by_contra! hbad
      have hi := GBLinnikWeilLastRow.xlate k (by omega)
      have hm : (55:ℝ) ≤ (k:ℝ) := by exact_mod_cast hbad
      linarith only [hi,hm,ht.1,h]
    exact row_spec (k:=k) ht (short_rows k hk')
  · have ha := GBLinnikWeilUniversalTail.universal_tail_conv_mass (U:=(U:ℝ))
      (by norm_num [U]) (le_of_not_gt h)
    have hs := mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 517/500)
    have hg := mul_le_mul_of_nonneg_right
      (by norm_num : (1:ℝ) ≤ (517/500)*(978/1000)) (G_nonneg (U:=(U:ℝ)) (by norm_num [U]) z)
    have hw : 0 ≤ (14/100:ℝ)*W z := mul_nonneg (by norm_num) (GBLinnikWeilTailMassNumerical.nonneg_hat z)
    nlinarith only [hs,hg,hw]

#print axioms short_rows
#print axioms majorant
end GBLinnikWeilLastRowNat
