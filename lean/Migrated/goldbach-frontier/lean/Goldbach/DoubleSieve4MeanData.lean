import Goldbach.DoubleSieve4MeanDataSound
import Goldbach.DoubleSieve4MeanDataRows
import Goldbach.DoubleSieve4MeanDataShard00
import Goldbach.DoubleSieve4MeanDataShard01
import Goldbach.DoubleSieve4MeanDataShard02
import Goldbach.DoubleSieve4MeanDataShard03
import Goldbach.DoubleSieve4MeanDataShard04
import Goldbach.DoubleSieve4MeanDataShard05
import Goldbach.DoubleSieve4MeanDataShard06
import Goldbach.DoubleSieve4MeanDataShard07
import Goldbach.DoubleSieve4MeanDataShard08
import Goldbach.DoubleSieve4MeanDataShard09
import Goldbach.DoubleSieve4MeanDataShard10
import Goldbach.DoubleSieve4MeanDataShard11
import Goldbach.DoubleSieve4MeanDataShard12
import Goldbach.DoubleSieve4MeanDataShard13
import Goldbach.DoubleSieve4MeanDataShard14
import Goldbach.DoubleSieve4MeanDataShard15
import Goldbach.DoubleSieve4MeanDataShard16
import Goldbach.DoubleSieve4MeanDataShard17
import Goldbach.DoubleSieve4MeanDataShard18
import Goldbach.DoubleSieve4MeanDataShard19

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach Goldbach.DS4Sign

theorem topPm1 : ds4BoxSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 83 0 361 [] = 344166139382977584303623077683 :=
  mSum_top' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 0 1 362 344166139382977584303623077683 (by norm_num) (by norm_num)
    mchunk00.1

theorem topNm1 : ds4BoxSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 83 0 361 [] = 5891305287497365359761138089939 :=
  mSum_top' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 0 1 362 5891305287497365359761138089939 (by norm_num) (by norm_num)
    mchunk00.2.1

theorem topPp1 : ds4BoxSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 83 0 361 [] = 3102681102467180186184004313618 :=
  mSum_top' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 0 1 362 3102681102467180186184004313618 (by norm_num) (by norm_num)
    mchunk00.2.2.1

theorem topNp1 : ds4BoxSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 83 0 361 [] = 0 :=
  mSum_top' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 0 1 362 0 (by norm_num) (by norm_num)
    mchunk00.2.2.2

theorem topPm2 : ds4BoxSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 83 0 361 [] = 1604405002875896532270802004848 :=
  mSum_top' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 181 1604405002875896532270802004848 (by norm_num) (by norm_num)
    (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [] 83 110 181 1020125019115053181729356857982 584279983760843350541445146866 1604405002875896532270802004848
      (by norm_num) (by norm_num) (by norm_num)
      mchunk01.1
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [] 110 157 181 542330180334922613853144716078 41949803425920736688300430788 584279983760843350541445146866
      (by norm_num) (by norm_num) (by norm_num)
      mchunk02.1
      mchunk03.1))

theorem topNm2 : ds4BoxSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 83 0 361 [] = 0 :=
  mSum_top' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 181 0 (by norm_num) (by norm_num)
    (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [] 83 110 181 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk01.2.1
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [] 110 157 181 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk02.2.1
      mchunk03.2.1))

theorem topPp2 : ds4BoxSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 83 0 361 [] = 0 :=
  mSum_top' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 181 0 (by norm_num) (by norm_num)
    (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [] 83 110 181 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk01.2.2.1
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [] 110 157 181 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk02.2.2.1
      mchunk03.2.2.1))

theorem topNp2 : ds4BoxSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 83 0 361 [] = 852219772789487246417522567046 :=
  mSum_top' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 181 852219772789487246417522567046 (by norm_num) (by norm_num)
    (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [] 83 110 181 577677178610380207638426404729 274542594179107038779096162317 852219772789487246417522567046
      (by norm_num) (by norm_num) (by norm_num)
      mchunk01.2.2.2
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [] 110 157 181 263466133688813752386747221805 11076460490293286392348940512 274542594179107038779096162317
      (by norm_num) (by norm_num) (by norm_num)
      mchunk02.2.2.2
      mchunk03.2.2.2))

theorem topPm3 : ds4BoxSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 83 0 361 [] = 13028993837984341315680901389 :=
  mSum_top' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 3 121 13028993837984341315680901389 (by norm_num) (by norm_num)
    (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 83 96 121 12332046778208257856381604009 696947059776083459299297380 13028993837984341315680901389
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 83 89 96 7996603968033542647486998540 4335442810174715208894605469 12332046778208257856381604009
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 83 86 89 4509650727098851033828556657 3486953240934691613658441883 7996603968033542647486998540
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 83 84 86 1618445040473148152171798684 2891205686625702881656757973 4509650727098851033828556657
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [83] 83 84 140 1618445040473148152171798684
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83] 83 112 140 1612359715687215215272847166 6085324785932936898951518 1618445040473148152171798684
      (by norm_num) (by norm_num) (by norm_num)
      mchunk04.1
      mchunk05.1))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 84 85 86 1503062761654457085024258738 1388142924971245796632499235 2891205686625702881656757973
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [84] 84 85 139 1503062761654457085024258738
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84] 84 114 139 1503062761654457085024258738 0 1503062761654457085024258738
      (by norm_num) (by norm_num) (by norm_num)
      mchunk06.1
      mchunk07.1))
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [85] 85 86 139 1388142924971245796632499235
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [85] 85 115 139 1388142924971245796632499235 0 1388142924971245796632499235
      (by norm_num) (by norm_num) (by norm_num)
      mchunk08.1
      mchunk09.1))))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 86 87 89 1274481075410880035273387945 2212472165523811578385053938 3486953240934691613658441883
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [86] 86 87 138 1274481075410880035273387945
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [86] 86 117 138 1274481075410880035273387945 0 1274481075410880035273387945
      (by norm_num) (by norm_num) (by norm_num)
      mchunk10.1
      mchunk11.1))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 87 88 89 1161969455709192116515383119 1050502709814619461869670819 2212472165523811578385053938
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [87] 87 88 138 1161969455709192116515383119
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [87] 87 119 138 1161969455709192116515383119 0 1161969455709192116515383119
      (by norm_num) (by norm_num) (by norm_num)
      mchunk12.1
      mchunk13.1))
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [88] 88 89 137 1050502709814619461869670819
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [88] 88 121 137 1050502709814619461869670819 0 1050502709814619461869670819
      (by norm_num) (by norm_num) (by norm_num)
      mchunk14.1
      mchunk15.1)))))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 89 92 96 2491616079634289933100665339 1843826730540425275793940130 4335442810174715208894605469
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 89 90 92 939977506738674089081613876 1551638572895615844019051463 2491616079634289933100665339
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [89] 89 90 137 939977506738674089081613876
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [89] 89 122 137 939977506738674089081613876 0 939977506738674089081613876
      (by norm_num) (by norm_num) (by norm_num)
      mchunk16.1
      mchunk17.1))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 90 91 92 830292168317358153695751305 721346404578257690323300158 1551638572895615844019051463
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [90] 90 91 136 830292168317358153695751305
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [90] 90 124 136 830292168317358153695751305 0 830292168317358153695751305
      (by norm_num) (by norm_num) (by norm_num)
      mchunk18.1
      mchunk19.1))
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [91] 91 92 136 721346404578257690323300158
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [91] 91 126 136 721346404578257690323300158 0 721346404578257690323300158
      (by norm_num) (by norm_num) (by norm_num)
      mchunk20.1
      mchunk21.1))))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 92 94 96 1118760555639170064785508384 725066174901255211008431746 1843826730540425275793940130
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 92 93 94 613040993545311083558554652 505719562093858981226953732 1118760555639170064785508384
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [92] 92 93 135 613040993545311083558554652
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [92] 92 128 135 613040993545311083558554652 0 613040993545311083558554652
      (by norm_num) (by norm_num) (by norm_num)
      mchunk22.1
      mchunk23.1))
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [93] 93 94 135 505719562093858981226953732
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [93] 93 131 135 505719562093858981226953732 0 505719562093858981226953732
      (by norm_num) (by norm_num) (by norm_num)
      mchunk24.1
      mchunk25.1)))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 94 95 96 406288863183217928456544325 318777311718037282551887421 725066174901255211008431746
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [94] 94 95 134 406288863183217928456544325
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [94] 94 133 134 406288863183217928456544325 0 406288863183217928456544325
      (by norm_num) (by norm_num) (by norm_num)
      mchunk26.1
      mchunk27.1))
      mchunk28.1))))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 96 103 121 696620508520380515978689252 326551255702943320608128 696947059776083459299297380
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 96 99 103 544042449866579740052077958 152578058653800775926611294 696620508520380515978689252
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 96 97 99 242747277698433825551419808 301295172168145914500658150 544042449866579740052077958
      (by norm_num) (by norm_num) (by norm_num)
      mchunk29.1
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 97 98 99 177786828785729687580974267 123508343382416226919683883 301295172168145914500658150
      (by norm_num) (by norm_num) (by norm_num)
      mchunk30.1
      mchunk31.1))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 99 101 103 125107954938824836271646352 27470103714975939654964942 152578058653800775926611294
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 99 100 101 79547227407064706946943343 45560727531760129324703009 125107954938824836271646352
      (by norm_num) (by norm_num) (by norm_num)
      mchunk32.1
      mchunk33.1)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 101 102 103 21226834317548420622626903 6243269397427519032338039 27470103714975939654964942
      (by norm_num) (by norm_num) (by norm_num)
      mchunk34.1
      mchunk35.1)))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 103 107 121 326551255702943320608128 0 326551255702943320608128
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 103 104 107 326551255702943320608128 0 326551255702943320608128
      (by norm_num) (by norm_num) (by norm_num)
      mchunk36.1
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 104 105 107 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk37.1
      mchunk38.1))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 107 112 121 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 107 109 112 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk39.1
      mchunk40.1)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 112 117 121 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk41.1
      mchunk42.1)))))

theorem topNm3 : ds4BoxSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 83 0 361 [] = 163508747412564313537585905245 :=
  mSum_top' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 3 121 163508747412564313537585905245 (by norm_num) (by norm_num)
    (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 83 96 121 115752939405707011845126351657 47755808006857301692459553588 163508747412564313537585905245
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 83 89 96 65864987664530921414098966392 49887951741176090431027385265 115752939405707011845126351657
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 83 86 89 35854046704600725655064944215 30010940959930195759034022177 65864987664530921414098966392
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 83 84 86 12690966905302603270583761590 23163079799298122384481182625 35854046704600725655064944215
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [83] 83 84 140 12690966905302603270583761590
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83] 83 112 140 9269123006627858952491938978 3421843898674744318091822612 12690966905302603270583761590
      (by norm_num) (by norm_num) (by norm_num)
      mchunk04.2.1
      mchunk05.2.1))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 84 85 86 11947161285844571302712773289 11215918513453551081768409336 23163079799298122384481182625
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [84] 84 85 139 11947161285844571302712773289
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84] 84 114 139 9148200781860155882350471653 2798960503984415420362301636 11947161285844571302712773289
      (by norm_num) (by norm_num) (by norm_num)
      mchunk06.2.1
      mchunk07.2.1))
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [85] 85 86 139 11215918513453551081768409336
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [85] 85 115 139 8778232581122256856645156775 2437685932331294225123252561 11215918513453551081768409336
      (by norm_num) (by norm_num) (by norm_num)
      mchunk08.2.1
      mchunk09.2.1))))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 86 87 89 10692067565173904562174910828 19318873394756291196859111349 30010940959930195759034022177
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [86] 86 87 138 10692067565173904562174910828
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [86] 86 117 138 8786781490958487631868413256 1905286074215416930306497572 10692067565173904562174910828
      (by norm_num) (by norm_num) (by norm_num)
      mchunk10.2.1
      mchunk11.2.1))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 87 88 89 9993822612516438281766576478 9325050782239852915092534871 19318873394756291196859111349
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [87] 87 88 138 9993822612516438281766576478
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [87] 87 119 138 8546982444976581176209766779 1446840167539857105556809699 9993822612516438281766576478
      (by norm_num) (by norm_num) (by norm_num)
      mchunk12.2.1
      mchunk13.2.1))
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [88] 88 89 137 9325050782239852915092534871
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [88] 88 121 137 8266761094068885716748531284 1058289688170967198344003587 9325050782239852915092534871
      (by norm_num) (by norm_num) (by norm_num)
      mchunk14.2.1
      mchunk15.2.1)))))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 89 92 96 24261184704407832734728806212 25626767036768257696298579053 49887951741176090431027385265
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 89 90 92 8688446818472775198014138274 15572737885935057536714667938 24261184704407832734728806212
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [89] 89 90 137 8688446818472775198014138274
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [89] 89 122 137 7832537984443796373654062363 855908834028978824360075911 8688446818472775198014138274
      (by norm_num) (by norm_num) (by norm_num)
      mchunk16.2.1
      mchunk17.2.1))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 90 91 92 8071403905195259031377587697 7501333980739798505337080241 15572737885935057536714667938
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [90] 90 91 136 8071403905195259031377587697
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [90] 90 124 136 7499495770131730354176386099 571908135063528677201201598 8071403905195259031377587697
      (by norm_num) (by norm_num) (by norm_num)
      mchunk18.2.1
      mchunk19.2.1))
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [91] 91 92 136 7501333980739798505337080241
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [91] 91 126 136 7152854664643143850827479217 348479316096654654509601024 7501333980739798505337080241
      (by norm_num) (by norm_num) (by norm_num)
      mchunk20.2.1
      mchunk21.2.1))))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 92 94 96 13598251819803987268480138441 12028515216964270427818440612 25626767036768257696298579053
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 92 93 94 7007749389847924353411662338 6590502429956062915068476103 13598251819803987268480138441
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [92] 92 93 135 7007749389847924353411662338
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [92] 92 128 135 6825205134588853103115923010 182544255259071250295739328 7007749389847924353411662338
      (by norm_num) (by norm_num) (by norm_num)
      mchunk22.2.1
      mchunk23.2.1))
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [93] 93 94 135 6590502429956062915068476103
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [93] 93 131 135 6549014826268953226032069304 41487603687109689036406799 6590502429956062915068476103
      (by norm_num) (by norm_num) (by norm_num)
      mchunk24.2.1
      mchunk25.2.1)))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 94 95 96 6204882883429651004889892557 5823632333534619422928548055 12028515216964270427818440612
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [94] 94 95 134 6204882883429651004889892557
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [94] 94 133 134 6202630933180125990144585658 2251950249525014745306899 6204882883429651004889892557
      (by norm_num) (by norm_num) (by norm_num)
      mchunk26.2.1
      mchunk27.2.1))
      mchunk28.2.1))))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 96 103 121 30397999649583946774465135694 17357808357273354917994417894 47755808006857301692459553588
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 96 99 103 15222765688410380372829264347 15175233961173566401635871347 30397999649583946774465135694
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 96 97 99 5446460153728261595616933419 9776305534682118777212330928 15222765688410380372829264347
      (by norm_num) (by norm_num) (by norm_num)
      mchunk29.2.1
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 97 98 99 5073082737011015862601593224 4703222797671102914610737704 9776305534682118777212330928
      (by norm_num) (by norm_num) (by norm_num)
      mchunk30.2.1
      mchunk31.2.1))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 99 101 103 8309582457239160898369076914 6865651503934405503266794433 15175233961173566401635871347
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 99 100 101 4336608693359043608506413730 3972973763880117289862663184 8309582457239160898369076914
      (by norm_num) (by norm_num) (by norm_num)
      mchunk32.2.1
      mchunk33.2.1)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 101 102 103 3612055683150406386855922764 3253595820783999116410871669 6865651503934405503266794433
      (by norm_num) (by norm_num) (by norm_num)
      mchunk34.2.1
      mchunk35.2.1)))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 103 107 121 9571764998918228934626770138 7786043358355125983367647756 17357808357273354917994417894
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 103 104 107 2897338609764150448693089854 6674426389154078485933680284 9571764998918228934626770138
      (by norm_num) (by norm_num) (by norm_num)
      mchunk36.2.1
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 104 105 107 2545898936275802696404424369 4128527452878275789529255915 6674426389154078485933680284
      (by norm_num) (by norm_num) (by norm_num)
      mchunk37.2.1
      mchunk38.2.1))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 107 112 121 5872998271122109635807710635 1913045087233016347559937121 7786043358355125983367647756
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 107 109 112 3015647500208821928430203042 2857350770913287707377507593 5872998271122109635807710635
      (by norm_num) (by norm_num) (by norm_num)
      mchunk39.2.1
      mchunk40.2.1)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 112 117 121 1773066443334611598856719991 139978643898404748703217130 1913045087233016347559937121
      (by norm_num) (by norm_num) (by norm_num)
      mchunk41.2.1
      mchunk42.2.1)))))

theorem topPp3 : ds4BoxSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 83 0 361 [] = 38982917085063907074213063062 :=
  mSum_top' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 3 121 38982917085063907074213063062 (by norm_num) (by norm_num)
    (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 83 96 121 29605062154168257696949077428 9377854930895649377263985634 38982917085063907074213063062
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 83 89 96 17661408358720177736450555024 11943653795448079960498522404 29605062154168257696949077428
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 83 86 89 10045361836652023562116451460 7616046522068154174334103564 17661408358720177736450555024
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 83 84 86 3710092726981163225801426687 6335269109670860336315024773 10045361836652023562116451460
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [83] 83 84 140 3710092726981163225801426687
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83] 83 112 140 3049980098646195521067472070 660112628334967704733954617 3710092726981163225801426687
      (by norm_num) (by norm_num) (by norm_num)
      mchunk04.2.2.1
      mchunk05.2.2.1))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 84 85 86 3333519792317758109962598857 3001749317353102226352425916 6335269109670860336315024773
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [84] 84 85 139 3333519792317758109962598857
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84] 84 114 139 2821133032389567414770204033 512386759928190695192394824 3333519792317758109962598857
      (by norm_num) (by norm_num) (by norm_num)
      mchunk06.2.2.1
      mchunk07.2.2.1))
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [85] 85 86 139 3001749317353102226352425916
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [85] 85 115 139 2571767920740117358274824409 429981396612984868077601507 3001749317353102226352425916
      (by norm_num) (by norm_num) (by norm_num)
      mchunk08.2.2.1
      mchunk09.2.2.1))))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 86 87 89 2758488950826930060988315479 4857557571241224113345788085 7616046522068154174334103564
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [86] 86 87 138 2758488950826930060988315479
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [86] 86 117 138 2425091649795780214469818637 333397301031149846518496842 2758488950826930060988315479
      (by norm_num) (by norm_num) (by norm_num)
      mchunk10.2.2.1
      mchunk11.2.2.1))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 87 88 89 2533520754055695929726538236 2324036817185528183619249849 4857557571241224113345788085
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [87] 87 88 138 2533520754055695929726538236
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [87] 87 119 138 2283089913763520430076476201 250430840292175499650062035 2533520754055695929726538236
      (by norm_num) (by norm_num) (by norm_num)
      mchunk12.2.2.1
      mchunk13.2.2.1))
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [88] 88 89 137 2324036817185528183619249849
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [88] 88 121 137 2143077235300756148246081935 180959581884772035373167914 2324036817185528183619249849
      (by norm_num) (by norm_num) (by norm_num)
      mchunk14.2.2.1
      mchunk15.2.2.1)))))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 89 92 96 5938861820379770611706919991 6004791975068309348791602413 11943653795448079960498522404
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 89 90 92 2136811154149692182196570131 3802050666230078429510349860 5938861820379770611706919991
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [89] 89 90 137 2136811154149692182196570131
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [89] 89 122 137 1990896796648201333375640884 145914357501490848820929247 2136811154149692182196570131
      (by norm_num) (by norm_num) (by norm_num)
      mchunk16.2.2.1
      mchunk17.2.2.1))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 90 91 92 1973936532237227982133580540 1828114133992850447376769320 3802050666230078429510349860
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [90] 90 91 136 1973936532237227982133580540
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [90] 90 124 136 1877636767650170986613336311 96299764587056995520244229 1973936532237227982133580540
      (by norm_num) (by norm_num) (by norm_num)
      mchunk18.2.2.1
      mchunk19.2.2.1))
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [91] 91 92 136 1828114133992850447376769320
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [91] 91 126 136 1770272740501549309096920126 57841393491301138279849194 1828114133992850447376769320
      (by norm_num) (by norm_num) (by norm_num)
      mchunk20.2.2.1
      mchunk21.2.2.1))))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 92 94 96 3257024728917628898789196706 2747767246150680450002405707 6004791975068309348791602413
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 92 93 94 1693332882855549565098863499 1563691846062079333690333207 3257024728917628898789196706
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [92] 92 93 135 1693332882855549565098863499
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [92] 92 128 135 1663706564992684665540593129 29626317862864899558270370 1693332882855549565098863499
      (by norm_num) (by norm_num) (by norm_num)
      mchunk22.2.2.1
      mchunk23.2.2.1))
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [93] 93 94 135 1563691846062079333690333207
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [93] 93 131 135 1557360188191047747273366605 6331657871031586416966602 1563691846062079333690333207
      (by norm_num) (by norm_num) (by norm_num)
      mchunk24.2.2.1
      mchunk25.2.2.1)))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 94 95 96 1438500638895456411719768423 1309266607255224038282637284 2747767246150680450002405707
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [94] 94 95 134 1438500638895456411719768423
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [94] 94 133 134 1438184008831310108147524793 316630064146303572243630 1438500638895456411719768423
      (by norm_num) (by norm_num) (by norm_num)
      mchunk26.2.2.1
      mchunk27.2.2.1))
      mchunk28.2.2.1))))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 96 103 121 6221679053017679777686536317 3156175877877969599577449317 9377854930895649377263985634
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 96 99 103 3239149306993777146990227409 2982529746023902630696308908 6221679053017679777686536317
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 96 97 99 1189069493771559147560741521 2050079813222217999429485888 3239149306993777146990227409
      (by norm_num) (by norm_num) (by norm_num)
      mchunk29.2.2.1
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 97 98 99 1077111911028892690873086443 972967902193325308556399445 2050079813222217999429485888
      (by norm_num) (by norm_num) (by norm_num)
      mchunk30.2.2.1
      mchunk31.2.2.1))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 99 101 103 1661115334755460209269719476 1321414411268442421426589432 2982529746023902630696308908
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 99 100 101 875899768530631502998676297 785215566224828706271043179 1661115334755460209269719476
      (by norm_num) (by norm_num) (by norm_num)
      mchunk32.2.2.1
      mchunk33.2.2.1)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 101 102 103 700371019156202161858830642 621043392112240259567758790 1321414411268442421426589432
      (by norm_num) (by norm_num) (by norm_num)
      mchunk34.2.2.1
      mchunk35.2.2.1)))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 103 107 121 1793117685986053837165943491 1363058191891915762411505826 3156175877877969599577449317
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 103 104 107 547050411641514638933859515 1246067274344539198232083976 1793117685986053837165943491
      (by norm_num) (by norm_num) (by norm_num)
      mchunk36.2.2.1
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 104 105 107 477935410911852573691010443 768131863432686624541073533 1246067274344539198232083976
      (by norm_num) (by norm_num) (by norm_num)
      mchunk37.2.2.1
      mchunk38.2.2.1))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 107 112 121 1051395881197883277650842273 311662310694032484760663553 1363058191891915762411505826
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 107 109 112 549666704938141115894522374 501729176259742161756319899 1051395881197883277650842273
      (by norm_num) (by norm_num) (by norm_num)
      mchunk39.2.2.1
      mchunk40.2.2.1)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 112 117 121 290968495861526845808281642 20693814832505638952381911 311662310694032484760663553
      (by norm_num) (by norm_num) (by norm_num)
      mchunk41.2.2.1
      mchunk42.2.2.1)))))

theorem topNp3 : ds4BoxSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 83 0 361 [] = 1930216669986325834555003 :=
  mSum_top' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 3 121 1930216669986325834555003 (by norm_num) (by norm_num)
    (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 83 96 121 1930216669986325834555003 0 1930216669986325834555003
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 83 89 96 0 1930216669986325834555003 1930216669986325834555003
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 83 86 89 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 83 84 86 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [83] 83 84 140 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83] 83 112 140 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk04.2.2.2
      mchunk05.2.2.2))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 84 85 86 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [84] 84 85 139 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84] 84 114 139 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk06.2.2.2
      mchunk07.2.2.2))
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [85] 85 86 139 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [85] 85 115 139 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk08.2.2.2
      mchunk09.2.2.2))))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 86 87 89 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [86] 86 87 138 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [86] 86 117 138 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk10.2.2.2
      mchunk11.2.2.2))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 87 88 89 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [87] 87 88 138 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [87] 87 119 138 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk12.2.2.2
      mchunk13.2.2.2))
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [88] 88 89 137 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [88] 88 121 137 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk14.2.2.2
      mchunk15.2.2.2)))))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 89 92 96 0 1930216669986325834555003 1930216669986325834555003
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 89 90 92 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [89] 89 90 137 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [89] 89 122 137 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk16.2.2.2
      mchunk17.2.2.2))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 90 91 92 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [90] 90 91 136 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [90] 90 124 136 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk18.2.2.2
      mchunk19.2.2.2))
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [91] 91 92 136 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [91] 91 126 136 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk20.2.2.2
      mchunk21.2.2.2))))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 92 94 96 1930216669986325834555003 0 1930216669986325834555003
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 92 93 94 1930216669986325834555003 0 1930216669986325834555003
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [92] 92 93 135 1930216669986325834555003
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [92] 92 128 135 1930216669986325834555003 0 1930216669986325834555003
      (by norm_num) (by norm_num) (by norm_num)
      mchunk22.2.2.2
      mchunk23.2.2.2))
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [93] 93 94 135 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [93] 93 131 135 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk24.2.2.2
      mchunk25.2.2.2)))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 94 95 96 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [94] 94 95 134 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [94] 94 133 134 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk26.2.2.2
      mchunk27.2.2.2))
      mchunk28.2.2.2))))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 96 103 121 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 96 99 103 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 96 97 99 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk29.2.2.2
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 97 98 99 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk30.2.2.2
      mchunk31.2.2.2))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 99 101 103 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 99 100 101 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk32.2.2.2
      mchunk33.2.2.2)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 101 102 103 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk34.2.2.2
      mchunk35.2.2.2)))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 103 107 121 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 103 104 107 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk36.2.2.2
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 104 105 107 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk37.2.2.2
      mchunk38.2.2.2))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 107 112 121 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 107 109 112 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk39.2.2.2
      mchunk40.2.2.2)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 112 117 121 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk41.2.2.2
      mchunk42.2.2.2)))))

theorem topPm4 : ds4BoxSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 4 83 0 361 [] = 84045820093986315723909586 :=
  mSum_top' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 4 91 84045820093986315723909586 (by norm_num) (by norm_num)
    (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 83 86 91 64684556332568306596429282 19361263761418009127480304 84045820093986315723909586
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 83 84 86 28065920669257060376300609 36618635663311246220128673 64684556332568306596429282
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [83] 83 84 93 28065920669257060376300609
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 83 87 93 16029849385863248023781031 12036071283393812352519578 28065920669257060376300609
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 83 85 87 7956932323574355582179523 8072917062288892441601508 16029849385863248023781031
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 83 84 85 2974058556183773008336774 4982873767390582573842749 7956932323574355582179523
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [83] [83, 83] 83 84 98 2974058556183773008336774
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 83] 83 92 98 2316823501656907883845277 657235054526865124491497 2974058556183773008336774
      (by norm_num) (by norm_num) (by norm_num)
      mchunk43.1
      mchunk44.1))
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [83] [83, 84] 84 85 98 4982873767390582573842749
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 84] 84 93 98 4195972632776212979789607 786901134614369594053142 4982873767390582573842749
      (by norm_num) (by norm_num) (by norm_num)
      mchunk45.1
      mchunk46.1)))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 85 86 87 4233924704961761267841184 3838992357327131173760324 8072917062288892441601508
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [83] [83, 85] 85 86 97 4233924704961761267841184
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 85] 85 94 97 3932187990891079383636867 301736714070681884204317 4233924704961761267841184
      (by norm_num) (by norm_num) (by norm_num)
      mchunk47.1
      mchunk48.1))
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [83] [83, 86] 86 87 97 3838992357327131173760324
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 86] 86 95 97 3805711979822470696824814 33280377504660476935510 3838992357327131173760324
      (by norm_num) (by norm_num) (by norm_num)
      mchunk49.1
      mchunk50.1))))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 87 89 93 5991759824764928214961875 6044311458628884137557703 12036071283393812352519578
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 87 88 89 3373869012613676948193510 2617890812151251266768365 5991759824764928214961875
      (by norm_num) (by norm_num) (by norm_num)
      mchunk51.1
      mchunk52.1)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 89 90 93 3283393426581487737115649 2760918032047396400442054 6044311458628884137557703
      (by norm_num) (by norm_num) (by norm_num)
      mchunk53.1
      mchunk54.1))))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 84 85 86 21040299992847742140284384 15578335670463504079844289 36618635663311246220128673
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [84] 84 85 93 21040299992847742140284384
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 84 87 93 10414753910164720276182153 10625546082683021864102231 21040299992847742140284384
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 84 85 87 2315406583768197751395573 8099347326396522524786580 10414753910164720276182153
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [84] [84, 84] 84 85 97 2315406583768197751395573
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 84] 84 93 97 2020396552334226804901533 295010031433970946494040 2315406583768197751395573
      (by norm_num) (by norm_num) (by norm_num)
      mchunk55.1
      mchunk56.1))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 85 86 87 4185898596403603612337964 3913448729992918912448616 8099347326396522524786580
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [84] [84, 85] 85 86 97 4185898596403603612337964
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 85] 85 94 97 4021056132516327294128139 164842463887276318209825 4185898596403603612337964
      (by norm_num) (by norm_num) (by norm_num)
      mchunk57.1
      mchunk58.1))
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [84] [84, 86] 86 87 96 3913448729992918912448616
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 86] 86 95 96 3904510444692089141359654 8938285300829771088962 3913448729992918912448616
      (by norm_num) (by norm_num) (by norm_num)
      mchunk59.1
      mchunk60.1))))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 87 89 93 5961909515080023199903295 4663636567602998664198936 10625546082683021864102231
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 87 88 89 3394544715557659975007990 2567364799522363224895305 5961909515080023199903295
      (by norm_num) (by norm_num) (by norm_num)
      mchunk61.1
      mchunk62.1)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 89 91 93 4196892456690857696582284 466744110912140967616652 4663636567602998664198936
      (by norm_num) (by norm_num) (by norm_num)
      mchunk63.1
      mchunk64.1))))
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [85] 85 86 93 15578335670463504079844289
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [85] 85 87 93 6187239000592723759421760 9391096669870780320422529 15578335670463504079844289
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [85] 85 86 87 2106621222459082870752523 4080617778133640888669237 6187239000592723759421760
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [85] [85, 85] 85 86 96 2106621222459082870752523
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [85, 85] 85 94 96 2053334448127153808808642 53286774331929061943881 2106621222459082870752523
      (by norm_num) (by norm_num) (by norm_num)
      mchunk65.1
      mchunk66.1))
      mchunk67.1)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [85] 87 88 93 3398416217705568180546951 5992680452165212139875578 9391096669870780320422529
      (by norm_num) (by norm_num) (by norm_num)
      mchunk68.1
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [85] 88 89 93 2464037300265264907608270 3528643151899947232267308 5992680452165212139875578
      (by norm_num) (by norm_num) (by norm_num)
      mchunk69.1
      mchunk70.1))))))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 86 88 91 16810684495041348363570550 2550579266376660763909754 19361263761418009127480304
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 86 87 88 10329122193249121449240617 6481562301792226914329933 16810684495041348363570550
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [86] 86 87 92 10329122193249121449240617
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [86] 86 88 92 5391346023544242098930856 4937776169704879350309761 10329122193249121449240617
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [86] 86 87 88 2051455896803942472419014 3339890126740299626511842 5391346023544242098930856
      (by norm_num) (by norm_num) (by norm_num)
      mchunk71.1
      mchunk72.1)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [86] 88 89 92 2304698478420557624497517 2633077691284321725812244 4937776169704879350309761
      (by norm_num) (by norm_num) (by norm_num)
      mchunk73.1
      mchunk74.1)))
      (mSum_cell' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [87] 87 88 92 6481562301792226914329933
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [87] 87 88 92 1977016294451616613277411 4504546007340610301052522 6481562301792226914329933
      (by norm_num) (by norm_num) (by norm_num)
      mchunk75.1
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [87] 88 90 92 4119973802415093188018335 384572204925517113034187 4504546007340610301052522
      (by norm_num) (by norm_num) (by norm_num)
      mchunk76.1
      mchunk77.1))))
      (mSum_split' (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 88 89 91 2220327732600045287544157 330251533776615476365597 2550579266376660763909754
      (by norm_num) (by norm_num) (by norm_num)
      mchunk78.1
      mchunk79.1)))

theorem topNm4 : ds4BoxSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 4 83 0 361 [] = 4122580249957751085173857 :=
  mSum_top' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 4 91 4122580249957751085173857 (by norm_num) (by norm_num)
    (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 83 86 91 3953286015880514092149368 169294234077236993024489 4122580249957751085173857
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 83 84 86 2331706333981661250445931 1621579681898852841703437 3953286015880514092149368
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [83] 83 84 93 2331706333981661250445931
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 83 87 93 2326702744447206745866660 5003589534454504579271 2331706333981661250445931
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 83 85 87 1576196429210872431961725 750506315236334313904935 2326702744447206745866660
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 83 84 85 694958456703579288776145 881237972507293143185580 1576196429210872431961725
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [83] [83, 83] 83 84 98 694958456703579288776145
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 83] 83 92 98 694035533879417932595773 922922824161356180372 694958456703579288776145
      (by norm_num) (by norm_num) (by norm_num)
      mchunk43.2.1
      mchunk44.2.1))
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [83] [83, 84] 84 85 98 881237972507293143185580
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 84] 84 93 98 879395936370902943556054 1842036136390199629526 881237972507293143185580
      (by norm_num) (by norm_num) (by norm_num)
      mchunk45.2.1
      mchunk46.2.1)))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 85 86 87 548173811553264594271607 202332503683069719633328 750506315236334313904935
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [83] [83, 85] 85 86 97 548173811553264594271607
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 85] 85 94 97 547254769221827468570343 919042331437125701264 548173811553264594271607
      (by norm_num) (by norm_num) (by norm_num)
      mchunk47.2.1
      mchunk48.2.1))
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [83] [83, 86] 86 87 97 202332503683069719633328
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 86] 86 95 97 202332503683069719633328 0 202332503683069719633328
      (by norm_num) (by norm_num) (by norm_num)
      mchunk49.2.1
      mchunk50.2.1))))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 87 89 93 3068064533842107437753 1935525000612397141518 5003589534454504579271
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 87 88 89 1961909983913911399216 1106154549928196038537 3068064533842107437753
      (by norm_num) (by norm_num) (by norm_num)
      mchunk51.2.1
      mchunk52.2.1)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [83] 89 90 93 0 1935525000612397141518 1935525000612397141518
      (by norm_num) (by norm_num) (by norm_num)
      mchunk53.2.1
      mchunk54.2.1))))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 84 85 86 1203001215696977135143973 418578466201875706559464 1621579681898852841703437
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [84] 84 85 93 1203001215696977135143973
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 84 87 93 1195843606378142001115756 7157609318835134028217 1203001215696977135143973
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 84 85 87 416916475779773174565491 778927130598368826550265 1195843606378142001115756
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [84] [84, 84] 84 85 97 416916475779773174565491
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 84] 84 93 97 415997267876157407200184 919207903615767365307 416916475779773174565491
      (by norm_num) (by norm_num) (by norm_num)
      mchunk55.2.1
      mchunk56.2.1))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 85 86 87 588370639898000987145243 190556490700367839405022 778927130598368826550265
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [84] [84, 85] 85 86 97 588370639898000987145243
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 85] 85 94 97 588307477800694472274326 63162097306514870917 588370639898000987145243
      (by norm_num) (by norm_num) (by norm_num)
      mchunk57.2.1
      mchunk58.2.1))
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [84] [84, 86] 86 87 96 190556490700367839405022
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [84, 86] 86 95 96 190556490700367839405022 0 190556490700367839405022
      (by norm_num) (by norm_num) (by norm_num)
      mchunk59.2.1
      mchunk60.2.1))))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 87 89 93 1357438062138771649500 5800171256696362378717 7157609318835134028217
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 87 88 89 1105551887903515642701 251886174235256006799 1357438062138771649500
      (by norm_num) (by norm_num) (by norm_num)
      mchunk61.2.1
      mchunk62.2.1)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [84] 89 91 93 5800171256696362378717 0 5800171256696362378717
      (by norm_num) (by norm_num) (by norm_num)
      mchunk63.2.1
      mchunk64.2.1))))
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [85] 85 86 93 418578466201875706559464
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [85] 85 87 93 410414032279944236077148 8164433921931470482316 418578466201875706559464
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [85] 85 86 87 256026717095557766254270 154387315184386469822878 410414032279944236077148
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [85] [85, 85] 85 86 96 256026717095557766254270
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [85, 85] 85 94 96 255995185624839456313465 31531470718309940805 256026717095557766254270
      (by norm_num) (by norm_num) (by norm_num)
      mchunk65.2.1
      mchunk66.2.1))
      mchunk67.2.1)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [85] 87 88 93 251784456693855241894 7912649465237615240422 8164433921931470482316
      (by norm_num) (by norm_num) (by norm_num)
      mchunk68.2.1
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [85] 88 89 93 188673236656128827275 7723976228581486413147 7912649465237615240422
      (by norm_num) (by norm_num) (by norm_num)
      mchunk69.2.1
      mchunk70.2.1))))))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 86 88 91 140101963469577716121003 29192270607659276903486 169294234077236993024489
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 86 87 88 40565733540925039304365 99536229928652676816638 140101963469577716121003
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [86] 86 87 92 40565733540925039304365
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [86] 86 88 92 32726351829585158716530 7839381711339880587835 40565733540925039304365
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [86] 86 87 88 32537728797429857577274 188623032155301139256 32726351829585158716530
      (by norm_num) (by norm_num) (by norm_num)
      mchunk71.2.1
      mchunk72.2.1)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [86] 88 89 92 125648050208586148884 7713733661131294438951 7839381711339880587835
      (by norm_num) (by norm_num) (by norm_num)
      mchunk73.2.1
      mchunk74.2.1)))
      (mSum_cell' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [87] 87 88 92 99536229928652676816638
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [87] 87 88 92 27738172562886880890918 71798057365765795925720 99536229928652676816638
      (by norm_num) (by norm_num) (by norm_num)
      mchunk75.2.1
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [87] 88 90 92 71798057365765795925720 0 71798057365765795925720
      (by norm_num) (by norm_num) (by norm_num)
      mchunk76.2.1
      mchunk77.2.1))))
      (mSum_split' (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 88 89 91 28134911692592374121609 1057358915066902781877 29192270607659276903486
      (by norm_num) (by norm_num) (by norm_num)
      mchunk78.2.1
      mchunk79.2.1)))

theorem topPp4 : ds4BoxSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 4 83 0 361 [] = 0 :=
  mSum_top' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 4 91 0 (by norm_num) (by norm_num)
    (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 83 86 91 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 83 84 86 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [83] 83 84 93 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 83 87 93 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 83 85 87 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 83 84 85 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [83] [83, 83] 83 84 98 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 83] 83 92 98 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk43.2.2.1
      mchunk44.2.2.1))
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [83] [83, 84] 84 85 98 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 84] 84 93 98 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk45.2.2.1
      mchunk46.2.2.1)))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 85 86 87 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [83] [83, 85] 85 86 97 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 85] 85 94 97 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk47.2.2.1
      mchunk48.2.2.1))
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [83] [83, 86] 86 87 97 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 86] 86 95 97 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk49.2.2.1
      mchunk50.2.2.1))))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 87 89 93 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 87 88 89 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk51.2.2.1
      mchunk52.2.2.1)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 89 90 93 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk53.2.2.1
      mchunk54.2.2.1))))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 84 85 86 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [84] 84 85 93 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 84 87 93 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 84 85 87 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [84] [84, 84] 84 85 97 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 84] 84 93 97 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk55.2.2.1
      mchunk56.2.2.1))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 85 86 87 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [84] [84, 85] 85 86 97 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 85] 85 94 97 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk57.2.2.1
      mchunk58.2.2.1))
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [84] [84, 86] 86 87 96 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 86] 86 95 96 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk59.2.2.1
      mchunk60.2.2.1))))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 87 89 93 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 87 88 89 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk61.2.2.1
      mchunk62.2.2.1)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 89 91 93 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk63.2.2.1
      mchunk64.2.2.1))))
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [85] 85 86 93 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [85] 85 87 93 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [85] 85 86 87 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [85] [85, 85] 85 86 96 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [85, 85] 85 94 96 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk65.2.2.1
      mchunk66.2.2.1))
      mchunk67.2.2.1)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [85] 87 88 93 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk68.2.2.1
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [85] 88 89 93 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk69.2.2.1
      mchunk70.2.2.1))))))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 86 88 91 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 86 87 88 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [86] 86 87 92 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [86] 86 88 92 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [86] 86 87 88 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk71.2.2.1
      mchunk72.2.2.1)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [86] 88 89 92 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk73.2.2.1
      mchunk74.2.2.1)))
      (mSum_cell' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [87] 87 88 92 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [87] 87 88 92 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk75.2.2.1
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [87] 88 90 92 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk76.2.2.1
      mchunk77.2.2.1))))
      (mSum_split' (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 88 89 91 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk78.2.2.1
      mchunk79.2.2.1)))

theorem topNp4 : ds4BoxSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 4 83 0 361 [] = 126150622230983020281103017 :=
  mSum_top' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 4 91 126150622230983020281103017 (by norm_num) (by norm_num)
    (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 83 86 91 103771083547547773723625748 22379538683435246557477269 126150622230983020281103017
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 83 84 86 46508165606453269241394329 57262917941094504482231419 103771083547547773723625748
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [83] 83 84 93 46508165606453269241394329
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 83 87 93 31732966598154825535629600 14775199008298443705764729 46508165606453269241394329
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 83 85 87 15958522312577274694360918 15774444285577550841268682 31732966598154825535629600
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 83 84 85 5789700313692194509098939 10168821998885080185261979 15958522312577274694360918
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [83] [83, 83] 83 84 98 5789700313692194509098939
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 83] 83 92 98 4774983861888573913140217 1014716451803620595958722 5789700313692194509098939
      (by norm_num) (by norm_num) (by norm_num)
      mchunk43.2.2.2
      mchunk44.2.2.2))
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [83] [83, 84] 84 85 98 10168821998885080185261979
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 84] 84 93 98 9228877307580150183751717 939944691304930001510262 10168821998885080185261979
      (by norm_num) (by norm_num) (by norm_num)
      mchunk45.2.2.2
      mchunk46.2.2.2)))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 85 86 87 8610612569566840878408569 7163831716010709962860113 15774444285577550841268682
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [83] [83, 85] 85 86 97 8610612569566840878408569
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 85] 85 94 97 8290724023044187408263997 319888546522653470144572 8610612569566840878408569
      (by norm_num) (by norm_num) (by norm_num)
      mchunk47.2.2.2
      mchunk48.2.2.2))
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [83] [83, 86] 86 87 97 7163831716010709962860113
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 86] 86 95 97 7127242821793748946172387 36588894216961016687726 7163831716010709962860113
      (by norm_num) (by norm_num) (by norm_num)
      mchunk49.2.2.2
      mchunk50.2.2.2))))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 87 89 93 10432890850881759040432197 4342308157416684665332532 14775199008298443705764729
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 87 88 89 5881983341545713416889026 4550907509336045623543171 10432890850881759040432197
      (by norm_num) (by norm_num) (by norm_num)
      mchunk51.2.2.2
      mchunk52.2.2.2)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [83] 89 90 93 2791028592939017105839797 1551279564477667559492735 4342308157416684665332532
      (by norm_num) (by norm_num) (by norm_num)
      mchunk53.2.2.2
      mchunk54.2.2.2))))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 84 85 86 33941116705311327639315155 23321801235783176842916264 57262917941094504482231419
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [84] 84 85 93 33941116705311327639315155
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 84 87 93 20386239506701250903214490 13554877198610076736100665 33941116705311327639315155
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 84 85 87 4863223151554510488010732 15523016355146740415203758 20386239506701250903214490
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [84] [84, 84] 84 85 97 4863223151554510488010732
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 84] 84 93 97 4516678669233647557303615 346544482320862930707117 4863223151554510488010732
      (by norm_num) (by norm_num) (by norm_num)
      mchunk55.2.2.2
      mchunk56.2.2.2))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 85 86 87 8449904480308092143644257 7073111874838648271559501 15523016355146740415203758
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [84] [84, 85] 85 86 97 8449904480308092143644257
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 85] 85 94 97 8258864412534949364488839 191040067773142779155418 8449904480308092143644257
      (by norm_num) (by norm_num) (by norm_num)
      mchunk57.2.2.2
      mchunk58.2.2.2))
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [84] [84, 86] 86 87 96 7073111874838648271559501
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [84, 86] 86 95 96 7063332153303700012047611 9779721534948259511890 7073111874838648271559501
      (by norm_num) (by norm_num) (by norm_num)
      mchunk59.2.2.2
      mchunk60.2.2.2))))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 87 89 93 10110587016468385959033612 3444290182141690777067053 13554877198610076736100665
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 87 88 89 5850983291032454518762493 4259603725435931440271119 10110587016468385959033612
      (by norm_num) (by norm_num) (by norm_num)
      mchunk61.2.2.2
      mchunk62.2.2.2)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [84] 89 91 93 3261794236145381394514128 182495945996309382552925 3444290182141690777067053
      (by norm_num) (by norm_num) (by norm_num)
      mchunk63.2.2.2
      mchunk64.2.2.2))))
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [85] 85 86 93 23321801235783176842916264
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [85] 85 87 93 11153041567730347737648654 12168759668052829105267610 23321801235783176842916264
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [85] 85 86 87 4070163576977597028279279 7082877990752750709369375 11153041567730347737648654
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [85] [85, 85] 85 86 96 4070163576977597028279279
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [85, 85] 85 94 96 4021786981654563187164021 48376595323033841115258 4070163576977597028279279
      (by norm_num) (by norm_num) (by norm_num)
      mchunk65.2.2.2
      mchunk66.2.2.2))
      mchunk67.2.2.2)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [85] 87 88 93 5698630203047981118305367 6470129465004847986962243 12168759668052829105267610
      (by norm_num) (by norm_num) (by norm_num)
      mchunk68.2.2.2
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [85] 88 89 93 3849925817077851888415488 2620203647926996098546755 6470129465004847986962243
      (by norm_num) (by norm_num) (by norm_num)
      mchunk69.2.2.2
      mchunk70.2.2.2))))))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 86 88 91 20482386021190254440073172 1897152662244992117404097 22379538683435246557477269
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 86 87 88 14081376129148630305039591 6401009892041624135033581 20482386021190254440073172
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [86] 86 87 92 14081376129148630305039591
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [86] 86 88 92 8850841554276083864635881 5230534574872546440403710 14081376129148630305039591
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [86] 86 87 88 3424433899005527861948627 5426407655270556002687254 8850841554276083864635881
      (by norm_num) (by norm_num) (by norm_num)
      mchunk71.2.2.2
      mchunk72.2.2.2)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [86] 88 89 92 3360973223741045218569510 1869561351131501221834200 5230534574872546440403710
      (by norm_num) (by norm_num) (by norm_num)
      mchunk73.2.2.2
      mchunk74.2.2.2)))
      (mSum_cell' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [87] 87 88 92 6401009892041624135033581
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [87] 87 88 92 2377780265880919641665311 4023229626160704493368270 6401009892041624135033581
      (by norm_num) (by norm_num) (by norm_num)
      mchunk75.2.2.2
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [87] 88 90 92 3841114096891219524494747 182115529269484968873523 4023229626160704493368270
      (by norm_num) (by norm_num) (by norm_num)
      mchunk76.2.2.2
      mchunk77.2.2.2))))
      (mSum_split' (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 88 89 91 1731762263202463134700285 165390399042528982703812 1897152662244992117404097
      (by norm_num) (by norm_num) (by norm_num)
      mchunk78.2.2.2
      mchunk79.2.2.2)))

theorem totPm : totS (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) = 1961684181916952444205829893506 :=
  totS_eq (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 344166139382977584303623077683 1604405002875896532270802004848 13028993837984341315680901389 84045820093986315723909586 1961684181916952444205829893506
    topPm1 topPm2 topPm3 topPm4 (by norm_num)

theorem totNm : totS (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) = 6054818157490179631049809169041 :=
  totS_eq (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 5891305287497365359761138089939 0 163508747412564313537585905245 4122580249957751085173857 6054818157490179631049809169041
    topNm1 topNm2 topNm3 topNm4 (by norm_num)

theorem totPp : totS (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) = 3141664019552244093258217376680 :=
  totS_eq (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 3102681102467180186184004313618 0 38982917085063907074213063062 0 3141664019552244093258217376680
    topPp1 topPp2 topPp3 topPp4 (by norm_num)

theorem totNp : totS (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) = 852347853628388215763638225066 :=
  totS_eq (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 0 852219772789487246417522567046 1930216669986325834555003 126150622230983020281103017 852347853628388215763638225066
    topNp1 topNp2 topNp3 topNp4 (by norm_num)

theorem gridOK : ds4GridOK (gridF ds4GridRows) :=
  gridOK_of ds4GridRows gridI (ds4Loop_join _ _ _ _ gridS0 (ds4Loop_join _ _ _ _ gridS1 (ds4Loop_join _ _ _ _ gridS2 (ds4Loop_join _ _ _ _ gridS3 (ds4Loop_join _ _ _ _ gridS4 (ds4Loop_join _ _ _ _ gridS5 (ds4Loop_join _ _ _ _ gridS6 gridS7)))))))

theorem meanM : (((((1961684181916952444205829893506 : ℕ) : ℚ) - ((6054818157490179631049809169041 : ℕ) : ℚ)) / 10 ^ 30 : ℚ) : ℝ) ≤
    ds4MeanLB (tabN false tabM1 tabM2 tabM3 tabM4) (gridF ds4GridRows) :=
  meanLB_of false ds4GridRows tabM1 tabM2 tabM3 tabM4 1961684181916952444205829893506 6054818157490179631049809169041 totPm totNm

theorem meanP : (((((3141664019552244093258217376680 : ℕ) : ℚ) - ((852347853628388215763638225066 : ℕ) : ℚ)) / 10 ^ 30 : ℚ) : ℝ) ≤
    ds4MeanLB (tabN true tabP1 tabP2 tabP3 tabP4) (gridF ds4GridRows) :=
  meanLB_of true ds4GridRows tabP1 tabP2 tabP3 tabP4 3141664019552244093258217376680 852347853628388215763638225066 totPp totNp

end Goldbach.DS4Mean
