import Goldbach.DoubleSieve2MeanDataSound
import Goldbach.DoubleSieve2MeanDataShard00
import Goldbach.DoubleSieve2MeanDataShard01
import Goldbach.DoubleSieve2MeanDataShard02
import Goldbach.DoubleSieve2MeanDataShard03
import Goldbach.DoubleSieve2MeanDataRows

/-!
# Double sieve 2 mean certificate: the joins (module D2-data, generated)

Term-mode joins of the chunk sums (`mSum_split'`, `mSum_cell'`, `mSum_top'`, `totS_eq`) and of the
grid checks; the certified lower bounds `meanM`, `meanP` of `ds2MeanLB` for the minorant and the
negated majorant on the grid `gridF ds2GridRows` (generated certificate data).
-/

namespace Goldbach.DS2Mean

open Goldbach Goldbach.DS2Sign

theorem topPm1 : ds2BoxSum (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 1 44 0 189 [] = 226475620494170098813284514120 :=
  mSum_top' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 0 1 190 226475620494170098813284514120 (by norm_num) (by norm_num)
    mchunk00.1

theorem topPm2 : ds2BoxSum (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 44 0 189 [] = 1531710849502182467878417814081 :=
  mSum_top' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 1 2 95 1531710849502182467878417814081 (by norm_num) (by norm_num)
    mchunk01.1

theorem topPm3 : ds2BoxSum (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 3 44 0 189 [] = 6641873356237425030809260154 :=
  mSum_top' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 3 64 6641873356237425030809260154 (by norm_num) (by norm_num)
    (mSum_split' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 44 45 64 1717532019996620392545669713 4924341336240804638263590441 6641873356237425030809260154
      (by norm_num) (by norm_num) (by norm_num)
      mchunk02.1
      (mSum_split' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 45 46 64 1341015226620169112866383049 3583326109620635525397207392 4924341336240804638263590441
      (by norm_num) (by norm_num) (by norm_num)
      mchunk03.1
      (mSum_split' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 46 47 64 1072618444627018108046459692 2510707664993617417350747700 3583326109620635525397207392
      (by norm_num) (by norm_num) (by norm_num)
      mchunk04.1
      (mSum_split' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 47 48 64 900909527823053394933006046 1609798137170564022417741654 2510707664993617417350747700
      (by norm_num) (by norm_num) (by norm_num)
      mchunk05.1
      (mSum_split' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 48 50 64 1177193894246285821099222384 432604242924278201318519270 1609798137170564022417741654
      (by norm_num) (by norm_num) (by norm_num)
      mchunk06.1
      (mSum_split' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 50 52 64 390746994482842474560894095 41857248441435726757625175 432604242924278201318519270
      (by norm_num) (by norm_num) (by norm_num)
      mchunk07.1
      (mSum_split' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 52 55 64 41857248441435726757625175 0 41857248441435726757625175
      (by norm_num) (by norm_num) (by norm_num)
      mchunk08.1
      (mSum_split' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 55 61 64 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk09.1
      mchunk10.1))))))))

theorem topPm4 : ds2BoxSum (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 4 44 0 189 [] = 14973216307152184656969122 :=
  mSum_top' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 3 4 48 14973216307152184656969122 (by norm_num) (by norm_num)
    (mSum_split' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 44 45 48 11152223801658966435726243 3820992505493218221242879 14973216307152184656969122
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [44] 44 45 49 11152223801658966435726243
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [44] 44 45 49 3945847125678074165717804 7206376675980892270008439 11152223801658966435726243
      (by norm_num) (by norm_num) (by norm_num)
      mchunk11.1
      (mSum_split' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [44] 45 47 49 6652532239274102816821715 553844436706789453186724 7206376675980892270008439
      (by norm_num) (by norm_num) (by norm_num)
      mchunk12.1
      mchunk13.1)))
      (mSum_split' (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 45 46 48 3335028631149881499597442 485963874343336721645437 3820992505493218221242879
      (by norm_num) (by norm_num) (by norm_num)
      mchunk14.1
      mchunk15.1))

theorem totPm : totS (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) = 1764843316568897143907168557477 :=
  totS_eq (boxP false ds2GridRows tabM1 tabM2 tabM3 tabM4) 226475620494170098813284514120 1531710849502182467878417814081 6641873356237425030809260154 14973216307152184656969122 1764843316568897143907168557477
    topPm1 topPm2 topPm3 topPm4 (by norm_num)

theorem topNm1 : ds2BoxSum (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 1 44 0 189 [] = 5848186663491274961357686958034 :=
  mSum_top' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 0 1 190 5848186663491274961357686958034 (by norm_num) (by norm_num)
    mchunk00.2.1

theorem topNm2 : ds2BoxSum (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 44 0 189 [] = 0 :=
  mSum_top' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 1 2 95 0 (by norm_num) (by norm_num)
    mchunk01.2.1

theorem topNm3 : ds2BoxSum (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 3 44 0 189 [] = 138614248027090492153876127334 :=
  mSum_top' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 3 64 138614248027090492153876127334 (by norm_num) (by norm_num)
    (mSum_split' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 44 45 64 20874229937586952641411574617 117740018089503539512464552717 138614248027090492153876127334
      (by norm_num) (by norm_num) (by norm_num)
      mchunk02.2.1
      (mSum_split' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 45 46 64 18474114499287590550884478978 99265903590215948961580073739 117740018089503539512464552717
      (by norm_num) (by norm_num) (by norm_num)
      mchunk03.2.1
      (mSum_split' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 46 47 64 15975775606143239024693358738 83290127984072709936886715001 99265903590215948961580073739
      (by norm_num) (by norm_num) (by norm_num)
      mchunk04.2.1
      (mSum_split' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 47 48 64 13528373781689607228815133275 69761754202383102708071581726 83290127984072709936886715001
      (by norm_num) (by norm_num) (by norm_num)
      mchunk05.2.1
      (mSum_split' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 48 50 64 22140808782328257984091764928 47620945420054844723979816798 69761754202383102708071581726
      (by norm_num) (by norm_num) (by norm_num)
      mchunk06.2.1
      (mSum_split' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 50 52 64 17390731956250513180458307413 30230213463804331543521509385 47620945420054844723979816798
      (by norm_num) (by norm_num) (by norm_num)
      mchunk07.2.1
      (mSum_split' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 52 55 64 18058343661019007764747838018 12171869802785323778773671367 30230213463804331543521509385
      (by norm_num) (by norm_num) (by norm_num)
      mchunk08.2.1
      (mSum_split' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 55 61 64 11923865203183839304441983925 248004599601484474331687442 12171869802785323778773671367
      (by norm_num) (by norm_num) (by norm_num)
      mchunk09.2.1
      mchunk10.2.1))))))))

theorem topNm4 : ds2BoxSum (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 4 44 0 189 [] = 0 :=
  mSum_top' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 3 4 48 0 (by norm_num) (by norm_num)
    (mSum_split' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 44 45 48 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [44] 44 45 49 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [44] 44 45 49 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk11.2.1
      (mSum_split' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 2 [44] 45 47 49 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk12.2.1
      mchunk13.2.1)))
      (mSum_split' (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 45 46 48 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk14.2.1
      mchunk15.2.1))

theorem totNm : totS (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) = 5986800911518365453511563085368 :=
  totS_eq (boxN false ds2GridRows tabM1 tabM2 tabM3 tabM4) 5848186663491274961357686958034 0 138614248027090492153876127334 0 5986800911518365453511563085368
    topNm1 topNm2 topNm3 topNm4 (by norm_num)

theorem topPp1 : ds2BoxSum (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 1 44 0 189 [] = 3038682436020719944657788081365 :=
  mSum_top' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 0 1 190 3038682436020719944657788081365 (by norm_num) (by norm_num)
    mchunk00.2.2.1

theorem topPp2 : ds2BoxSum (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 44 0 189 [] = 0 :=
  mSum_top' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 1 2 95 0 (by norm_num) (by norm_num)
    mchunk01.2.2.1

theorem topPp3 : ds2BoxSum (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 3 44 0 189 [] = 35752655742657620800638418246 :=
  mSum_top' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 3 64 35752655742657620800638418246 (by norm_num) (by norm_num)
    (mSum_split' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 44 45 64 6197729421762402542548277308 29554926320895218258090140938 35752655742657620800638418246
      (by norm_num) (by norm_num) (by norm_num)
      mchunk02.2.2.1
      (mSum_split' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 45 46 64 5310377292180349194430433719 24244549028714869063659707219 29554926320895218258090140938
      (by norm_num) (by norm_num) (by norm_num)
      mchunk03.2.2.1
      (mSum_split' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 46 47 64 4523689551878632398454801151 19720859476836236665204906068 24244549028714869063659707219
      (by norm_num) (by norm_num) (by norm_num)
      mchunk04.2.2.1
      (mSum_split' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 47 48 64 3838164065029882129964904490 15882695411806354535240001578 19720859476836236665204906068
      (by norm_num) (by norm_num) (by norm_num)
      mchunk05.2.2.1
      (mSum_split' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 48 50 64 5948384764922240141162099803 9934310646884114394077901775 15882695411806354535240001578
      (by norm_num) (by norm_num) (by norm_num)
      mchunk06.2.2.1
      (mSum_split' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 50 52 64 4117842544350975892030604462 5816468102533138502047297313 9934310646884114394077901775
      (by norm_num) (by norm_num) (by norm_num)
      mchunk07.2.2.1
      (mSum_split' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 52 55 64 3691121511177533562583557360 2125346591355604939463739953 5816468102533138502047297313
      (by norm_num) (by norm_num) (by norm_num)
      mchunk08.2.2.1
      (mSum_split' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 55 61 64 2090052194383124640620198829 35294396972480298843541124 2125346591355604939463739953
      (by norm_num) (by norm_num) (by norm_num)
      mchunk09.2.2.1
      mchunk10.2.2.1))))))))

theorem topPp4 : ds2BoxSum (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 4 44 0 189 [] = 0 :=
  mSum_top' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 3 4 48 0 (by norm_num) (by norm_num)
    (mSum_split' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 44 45 48 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [44] 44 45 49 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [44] 44 45 49 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk11.2.2.1
      (mSum_split' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [44] 45 47 49 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk12.2.2.1
      mchunk13.2.2.1)))
      (mSum_split' (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 45 46 48 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk14.2.2.1
      mchunk15.2.2.1))

theorem totPp : totS (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) = 3074435091763377565458426499611 :=
  totS_eq (boxP true ds2GridRows tabP1 tabP2 tabP3 tabP4) 3038682436020719944657788081365 0 35752655742657620800638418246 0 3074435091763377565458426499611
    topPp1 topPp2 topPp3 topPp4 (by norm_num)

theorem topNp1 : ds2BoxSum (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 1 44 0 189 [] = 0 :=
  mSum_top' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 0 1 190 0 (by norm_num) (by norm_num)
    mchunk00.2.2.2

theorem topNp2 : ds2BoxSum (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 44 0 189 [] = 827878545428418015232843059273 :=
  mSum_top' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 1 2 95 827878545428418015232843059273 (by norm_num) (by norm_num)
    mchunk01.2.2.2

theorem topNp3 : ds2BoxSum (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 3 44 0 189 [] = 0 :=
  mSum_top' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 3 64 0 (by norm_num) (by norm_num)
    (mSum_split' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 44 45 64 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk02.2.2.2
      (mSum_split' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 45 46 64 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk03.2.2.2
      (mSum_split' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 46 47 64 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk04.2.2.2
      (mSum_split' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 47 48 64 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk05.2.2.2
      (mSum_split' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 48 50 64 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk06.2.2.2
      (mSum_split' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 50 52 64 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk07.2.2.2
      (mSum_split' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 52 55 64 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk08.2.2.2
      (mSum_split' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 55 61 64 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk09.2.2.2
      mchunk10.2.2.2))))))))

theorem topNp4 : ds2BoxSum (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 4 44 0 189 [] = 0 :=
  mSum_top' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 3 4 48 0 (by norm_num) (by norm_num)
    (mSum_split' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 44 45 48 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [44] 44 45 49 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [44] 44 45 49 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk11.2.2.2
      (mSum_split' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 2 [44] 45 47 49 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk12.2.2.2
      mchunk13.2.2.2)))
      (mSum_split' (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 45 46 48 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk14.2.2.2
      mchunk15.2.2.2))

theorem totNp : totS (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) = 827878545428418015232843059273 :=
  totS_eq (boxN true ds2GridRows tabP1 tabP2 tabP3 tabP4) 0 827878545428418015232843059273 0 0 827878545428418015232843059273
    topNp1 topNp2 topNp3 topNp4 (by norm_num)

theorem gridOK : ds2GridOK (gridF ds2GridRows) :=
  gridOK_of ds2GridRows gridI (ds2Loop_join _ _ _ _ gridS0 (ds2Loop_join _ _ _ _ gridS1 (ds2Loop_join _ _ _ _ gridS2 gridS3)))

/-- Lower bound of the minorant's certified mean (`ds2MeanLB τm f`). -/
theorem meanM : (((((1764843316568897143907168557477 : ℕ) : ℚ) - ((5986800911518365453511563085368 : ℕ) : ℚ)) / 10 ^ 30 : ℚ) : ℝ) ≤
    ds2MeanLB (tabN false tabM1 tabM2 tabM3 tabM4) (gridF ds2GridRows) :=
  meanLB_of false ds2GridRows tabM1 tabM2 tabM3 tabM4 1764843316568897143907168557477 5986800911518365453511563085368 totPm totNm

/-- Lower bound of the negated majorant's certified mean (`ds2MeanLB (dsNeg τp) f`). -/
theorem meanP : (((((3074435091763377565458426499611 : ℕ) : ℚ) - ((827878545428418015232843059273 : ℕ) : ℚ)) / 10 ^ 30 : ℚ) : ℝ) ≤
    ds2MeanLB (tabN true tabP1 tabP2 tabP3 tabP4) (gridF ds2GridRows) :=
  meanLB_of true ds2GridRows tabP1 tabP2 tabP3 tabP4 3074435091763377565458426499611 827878545428418015232843059273 totPp totNp

end Goldbach.DS2Mean
