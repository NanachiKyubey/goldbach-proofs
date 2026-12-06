import Goldbach.DoubleSieve3MeanDataSound
import Goldbach.DoubleSieve3MeanDataRows
import Goldbach.DoubleSieve3MeanDataShard00
import Goldbach.DoubleSieve3MeanDataShard01
import Goldbach.DoubleSieve3MeanDataShard02
import Goldbach.DoubleSieve3MeanDataShard03
import Goldbach.DoubleSieve3MeanDataShard04
import Goldbach.DoubleSieve3MeanDataShard05
import Goldbach.DoubleSieve3MeanDataShard06
import Goldbach.DoubleSieve3MeanDataShard07
import Goldbach.DoubleSieve3MeanDataShard08
import Goldbach.DoubleSieve3MeanDataShard09
import Goldbach.DoubleSieve3MeanDataShard10
import Goldbach.DoubleSieve3MeanDataShard11

set_option Elab.async false

namespace Goldbach.DS3Mean

open Goldbach Goldbach.DS3Sign

theorem topPm1 : ds3BoxSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 68 0 295 [] = 341577269641323759718145077892 :=
  mSum_top' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 0 1 296 341577269641323759718145077892 (by norm_num) (by norm_num)
    mchunk00.1

theorem topNm1 : ds3BoxSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 68 0 295 [] = 5878764291357159900252817796250 :=
  mSum_top' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 0 1 296 5878764291357159900252817796250 (by norm_num) (by norm_num)
    mchunk00.2.1

theorem topPp1 : ds3BoxSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 68 0 295 [] = 3087247611372672705508901051359 :=
  mSum_top' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 0 1 296 3087247611372672705508901051359 (by norm_num) (by norm_num)
    mchunk00.2.2.1

theorem topNp1 : ds3BoxSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 68 0 295 [] = 0 :=
  mSum_top' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 0 1 296 0 (by norm_num) (by norm_num)
    mchunk00.2.2.2

theorem topPm2 : ds3BoxSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 68 0 295 [] = 1590316465016592137653744794839 :=
  mSum_top' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 148 1590316465016592137653744794839 (by norm_num) (by norm_num)
    (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [] 68 105 148 1345393885509929368544737071987 244922579506662769109007722852 1590316465016592137653744794839
      (by norm_num) (by norm_num) (by norm_num)
      mchunk01.1
      mchunk02.1)

theorem topNm2 : ds3BoxSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 68 0 295 [] = 0 :=
  mSum_top' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 148 0 (by norm_num) (by norm_num)
    (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [] 68 105 148 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk01.2.1
      mchunk02.2.1)

theorem topPp2 : ds3BoxSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 68 0 295 [] = 0 :=
  mSum_top' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 148 0 (by norm_num) (by norm_num)
    (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [] 68 105 148 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk01.2.2.1
      mchunk02.2.2.1)

theorem topNp2 : ds3BoxSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 68 0 295 [] = 844180396120160626895514101175 :=
  mSum_top' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 148 844180396120160626895514101175 (by norm_num) (by norm_num)
    (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [] 68 105 148 737465201041699967848052772839 106715195078460659047461328336 844180396120160626895514101175
      (by norm_num) (by norm_num) (by norm_num)
      mchunk01.2.2.2
      mchunk02.2.2.2)

theorem topPm3 : ds3BoxSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 3 68 0 295 [] = 13263132194103234277864009934 :=
  mSum_top' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 3 99 13263132194103234277864009934 (by norm_num) (by norm_num)
    (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 68 78 99 12296299445511484884073652237 966832748591749393790357697 13263132194103234277864009934
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 68 73 78 8249205580107161088431500099 4047093865404323795642152138 12296299445511484884073652237
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 68 70 73 3820245968269269756833799854 4428959611837891331597700245 8249205580107161088431500099
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 68 69 70 1998386558465390574679546198 1821859409803879182154253656 3820245968269269756833799854
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [68] 68 69 114 1998386558465390574679546198
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68] 68 102 114 1998386558465390574679546198 0 1998386558465390574679546198
      (by norm_num) (by norm_num) (by norm_num)
      mchunk03.1
      mchunk04.1))
      (mSum_cell' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [69] 69 70 114 1821859409803879182154253656
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [69] 69 104 114 1821859409803879182154253656 0 1821859409803879182154253656
      (by norm_num) (by norm_num) (by norm_num)
      mchunk05.1
      mchunk06.1)))
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 70 71 73 1647649416815098775927484177 2781310195022792555670216068 4428959611837891331597700245
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [70] 70 71 113 1647649416815098775927484177
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [70] 70 106 113 1647649416815098775927484177 0 1647649416815098775927484177
      (by norm_num) (by norm_num) (by norm_num)
      mchunk07.1
      mchunk08.1))
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 71 72 73 1475660052419900025126361332 1305650142602892530543854736 2781310195022792555670216068
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [71] 71 72 113 1475660052419900025126361332
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [71] 71 109 113 1475660052419900025126361332 0 1475660052419900025126361332
      (by norm_num) (by norm_num) (by norm_num)
      mchunk09.1
      mchunk10.1))
      (mSum_cell' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [72] 72 73 112 1305650142602892530543854736
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [72] 72 111 112 1305650142602892530543854736 0 1305650142602892530543854736
      (by norm_num) (by norm_num) (by norm_num)
      mchunk11.1
      mchunk12.1)))))
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 73 75 78 2108016227833006709651960689 1939077637571317085990191449 4047093865404323795642152138
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 73 74 75 1137384331613371515098196115 970631896219635194553764574 2108016227833006709651960689
      (by norm_num) (by norm_num) (by norm_num)
      mchunk13.1
      mchunk14.1)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 75 76 78 805165695347740420445441403 1133911942223576665544750046 1939077637571317085990191449
      (by norm_num) (by norm_num) (by norm_num)
      mchunk15.1
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 76 77 78 641566504081419296696729094 492345438142157368848020952 1133911942223576665544750046
      (by norm_num) (by norm_num) (by norm_num)
      mchunk16.1
      mchunk17.1))))
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 78 83 99 945911186058811505392018187 20921562532937888398339510 966832748591749393790357697
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 78 80 83 622315360925167983345142086 323595825133643522046876101 945911186058811505392018187
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 78 79 80 364686012848173119058492060 257629348076994864286650026 622315360925167983345142086
      (by norm_num) (by norm_num) (by norm_num)
      mchunk18.1
      mchunk19.1)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 80 81 83 170284850347570971290565721 153310974786072550756310380 323595825133643522046876101
      (by norm_num) (by norm_num) (by norm_num)
      mchunk20.1
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 81 82 83 101825776489203811478087758 51485198296868739278222622 153310974786072550756310380
      (by norm_num) (by norm_num) (by norm_num)
      mchunk21.1
      mchunk22.1)))
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 83 87 99 20921562532937888398339510 0 20921562532937888398339510
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 83 85 87 20921562532937888398339510 0 20921562532937888398339510
      (by norm_num) (by norm_num) (by norm_num)
      mchunk23.1
      mchunk24.1)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 87 90 99 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk25.1
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 90 95 99 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk26.1
      mchunk27.1)))))

theorem topNm3 : ds3BoxSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 3 68 0 295 [] = 161392676934368646848921119941 :=
  mSum_top' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 3 99 161392676934368646848921119941 (by norm_num) (by norm_num)
    (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 68 78 99 110230499038611720795580822515 51162177895756926053340297426 161392676934368646848921119941
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 68 73 78 66362120792194358617959432902 43868378246417362177621389613 110230499038611720795580822515
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 68 70 73 29613839678021583831998505663 36748281114172774785960927239 66362120792194358617959432902
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 68 69 70 15364195784758237762262450466 14249643893263346069736055197 29613839678021583831998505663
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [68] 68 69 114 15364195784758237762262450466
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68] 68 102 114 14279157184793061679485727743 1085038599965176082776722723 15364195784758237762262450466
      (by norm_num) (by norm_num) (by norm_num)
      mchunk03.2.1
      mchunk04.2.1))
      (mSum_cell' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [69] 69 70 114 14249643893263346069736055197
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [69] 69 104 114 13590281064034500816656675687 659362829228845253079379510 14249643893263346069736055197
      (by norm_num) (by norm_num) (by norm_num)
      mchunk05.2.1
      mchunk06.2.1)))
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 70 71 73 13170562927484680235108233476 23577718186688094550852693763 36748281114172774785960927239
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [70] 70 71 113 13170562927484680235108233476
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [70] 70 106 113 12826805158823714180385517143 343757768660966054722716333 13170562927484680235108233476
      (by norm_num) (by norm_num) (by norm_num)
      mchunk07.2.1
      mchunk08.2.1))
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 71 72 73 12301759634319748045654706381 11275958552368346505197987382 23577718186688094550852693763
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [71] 71 72 113 12301759634319748045654706381
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [71] 71 109 113 12224066972339727889557271175 77692661980020156097435206 12301759634319748045654706381
      (by norm_num) (by norm_num) (by norm_num)
      mchunk09.2.1
      mchunk10.2.1))
      (mSum_cell' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [] [72] 72 73 112 11275958552368346505197987382
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [72] 72 111 112 11271758753640629754593707942 4199798727716750604279440 11275958552368346505197987382
      (by norm_num) (by norm_num) (by norm_num)
      mchunk11.2.1
      mchunk12.2.1)))))
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 73 75 78 19741647778518596980529766688 24126730467898765197091622925 43868378246417362177621389613
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 73 74 75 10312295066745678172398408958 9429352711772918808131357730 19741647778518596980529766688
      (by norm_num) (by norm_num) (by norm_num)
      mchunk13.2.1
      mchunk14.2.1)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 75 76 78 8656059848693962047442383012 15470670619204803149649239913 24126730467898765197091622925
      (by norm_num) (by norm_num) (by norm_num)
      mchunk15.2.1
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 76 77 78 8022979382884215115665709338 7447691236320588033983530575 15470670619204803149649239913
      (by norm_num) (by norm_num) (by norm_num)
      mchunk16.2.1
      mchunk17.2.1))))
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 78 83 99 28861132656521222517233534395 22301045239235703536106763031 51162177895756926053340297426
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 78 80 83 13200206822714816679004482364 15660925833806405838229052031 28861132656521222517233534395
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 78 79 80 6880236189955465117568817037 6319970632759351561435665327 13200206822714816679004482364
      (by norm_num) (by norm_num) (by norm_num)
      mchunk18.2.1
      mchunk19.2.1)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 80 81 83 5766269169794144378820782264 9894656664012261459408269767 15660925833806405838229052031
      (by norm_num) (by norm_num) (by norm_num)
      mchunk20.2.1
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 81 82 83 5218522328250523024548097639 4676134335761738434860172128 9894656664012261459408269767
      (by norm_num) (by norm_num) (by norm_num)
      mchunk21.2.1
      mchunk22.2.1)))
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 83 87 99 13419396836222349879813307780 8881648403013353656293455251 22301045239235703536106763031
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 83 85 87 7743628296927903944983483371 5675768539294445934829824409 13419396836222349879813307780
      (by norm_num) (by norm_num) (by norm_num)
      mchunk23.2.1
      mchunk24.2.1)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 87 90 99 5340697732584226851154403502 3540950670429126805139051749 8881648403013353656293455251
      (by norm_num) (by norm_num) (by norm_num)
      mchunk25.2.1
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 90 95 99 3284075857308390535305686680 256874813120736269833365069 3540950670429126805139051749
      (by norm_num) (by norm_num) (by norm_num)
      mchunk26.2.1
      mchunk27.2.1)))))

theorem topPp3 : ds3BoxSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 3 68 0 295 [] = 38397708553058833193227464175 :=
  mSum_top' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 3 99 38397708553058833193227464175 (by norm_num) (by norm_num)
    (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 68 78 99 28206346927973839170095204665 10191361625084994023132259510 38397708553058833193227464175
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 68 73 78 17667130626336894256621826666 10539216301636944913473377999 28206346927973839170095204665
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 68 70 73 8314274362387308672110620386 9352856263949585584511206280 17667130626336894256621826666
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 68 69 70 4430394758317110327149747949 3883879604070198344960872437 8314274362387308672110620386
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [68] 68 69 114 4430394758317110327149747949
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68] 68 102 114 4228624994248438015200624225 201769764068672311949123724 4430394758317110327149747949
      (by norm_num) (by norm_num) (by norm_num)
      mchunk03.2.2.1
      mchunk04.2.2.1))
      (mSum_cell' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [69] 69 70 114 3883879604070198344960872437
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [69] 69 104 114 3769916608912695873223648043 113962995157502471737224394 3883879604070198344960872437
      (by norm_num) (by norm_num) (by norm_num)
      mchunk05.2.2.1
      mchunk06.2.2.1)))
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 70 71 73 3449523727071027769479893182 5903332536878557815031313098 9352856263949585584511206280
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [70] 70 71 113 3449523727071027769479893182
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [70] 70 106 113 3393576391186281896123659144 55947335884745873356234038 3449523727071027769479893182
      (by norm_num) (by norm_num) (by norm_num)
      mchunk07.2.2.1
      mchunk08.2.2.1))
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 71 72 73 3108493618274400756902066978 2794838918604157058129246120 5903332536878557815031313098
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [71] 71 72 113 3108493618274400756902066978
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [71] 71 109 113 3097025457463580194398725321 11468160810820562503341657 3108493618274400756902066978
      (by norm_num) (by norm_num) (by norm_num)
      mchunk09.2.2.1
      mchunk10.2.2.1))
      (mSum_cell' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [72] 72 73 112 2794838918604157058129246120
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [72] 72 111 112 2794272592190981282425942971 566326413175775703303149 2794838918604157058129246120
      (by norm_num) (by norm_num) (by norm_num)
      mchunk11.2.2.1
      mchunk12.2.2.1)))))
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 73 75 78 4826849121123474288163373625 5712367180513470625310004374 10539216301636944913473377999
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 73 74 75 2527189941322618267543364802 2299659179800856020620008823 4826849121123474288163373625
      (by norm_num) (by norm_num) (by norm_num)
      mchunk13.2.2.1
      mchunk14.2.2.1)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 75 76 78 2093877886971255605898205114 3618489293542215019411799260 5712367180513470625310004374
      (by norm_num) (by norm_num) (by norm_num)
      mchunk15.2.2.1
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 76 77 78 1902067379720806866191414317 1716421913821408153220384943 3618489293542215019411799260
      (by norm_num) (by norm_num) (by norm_num)
      mchunk16.2.2.1
      mchunk17.2.2.1))))
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 78 83 99 6059599611123790780320928664 4131762013961203242811330846 10191361625084994023132259510
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 78 80 83 2885075373069149699900619392 3174524238054641080420309272 6059599611123790780320928664
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 78 79 80 1528589140910146510980425454 1356486232159003188920193938 2885075373069149699900619392
      (by norm_num) (by norm_num) (by norm_num)
      mchunk18.2.2.1
      mchunk19.2.2.1)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 80 81 83 1198909303086004136875979339 1975614934968636943544329933 3174524238054641080420309272
      (by norm_num) (by norm_num) (by norm_num)
      mchunk20.2.2.1
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 81 82 83 1054361493806116479828064064 921253441162520463716265869 1975614934968636943544329933
      (by norm_num) (by norm_num) (by norm_num)
      mchunk21.2.2.1
      mchunk22.2.2.1)))
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 83 87 99 2554087279112695667501794982 1577674734848507575309535864 4131762013961203242811330846
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 83 85 87 1484705871078769683226637453 1069381408033925984275157529 2554087279112695667501794982
      (by norm_num) (by norm_num) (by norm_num)
      mchunk23.2.2.1
      mchunk24.2.2.1)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 87 90 99 978820667730739196171372628 598854067117768379138163236 1577674734848507575309535864
      (by norm_num) (by norm_num) (by norm_num)
      mchunk25.2.2.1
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 90 95 99 559844348040113731318308124 39009719077654647819855112 598854067117768379138163236
      (by norm_num) (by norm_num) (by norm_num)
      mchunk26.2.2.1
      mchunk27.2.2.1)))))

theorem topNp3 : ds3BoxSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 3 68 0 295 [] = 2197893256398355751756439 :=
  mSum_top' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 3 99 2197893256398355751756439 (by norm_num) (by norm_num)
    (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 68 78 99 2197893256398355751756439 0 2197893256398355751756439
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 68 73 78 78996213308235071048546 2118897043090120680707893 2197893256398355751756439
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 68 70 73 0 78996213308235071048546 78996213308235071048546
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 68 69 70 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [68] 68 69 114 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68] 68 102 114 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk03.2.2.2
      mchunk04.2.2.2))
      (mSum_cell' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [69] 69 70 114 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [69] 69 104 114 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk05.2.2.2
      mchunk06.2.2.2)))
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 70 71 73 0 78996213308235071048546 78996213308235071048546
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [70] 70 71 113 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [70] 70 106 113 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk07.2.2.2
      mchunk08.2.2.2))
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 71 72 73 0 78996213308235071048546 78996213308235071048546
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [71] 71 72 113 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [71] 71 109 113 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk09.2.2.2
      mchunk10.2.2.2))
      (mSum_cell' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [] [72] 72 73 112 78996213308235071048546
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [72] 72 111 112 78996213308235071048546 0 78996213308235071048546
      (by norm_num) (by norm_num) (by norm_num)
      mchunk11.2.2.2
      mchunk12.2.2.2)))))
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 73 75 78 461509582890870524644748 1657387460199250156063145 2118897043090120680707893
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 73 74 75 461509582890870524644748 0 461509582890870524644748
      (by norm_num) (by norm_num) (by norm_num)
      mchunk13.2.2.2
      mchunk14.2.2.2)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 75 76 78 1657387460199250156063145 0 1657387460199250156063145
      (by norm_num) (by norm_num) (by norm_num)
      mchunk15.2.2.2
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 76 77 78 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk16.2.2.2
      mchunk17.2.2.2))))
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 78 83 99 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 78 80 83 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 78 79 80 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk18.2.2.2
      mchunk19.2.2.2)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 80 81 83 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk20.2.2.2
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 81 82 83 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk21.2.2.2
      mchunk22.2.2.2)))
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 83 87 99 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 83 85 87 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk23.2.2.2
      mchunk24.2.2.2)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 87 90 99 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk25.2.2.2
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 90 95 99 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk26.2.2.2
      mchunk27.2.2.2)))))

theorem topPm4 : ds3BoxSum (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 4 68 0 295 [] = 121749388437362772206286899 :=
  mSum_top' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 3 4 74 121749388437362772206286899 (by norm_num) (by norm_num)
    (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 68 70 74 88994818281575765641362316 32754570155787006564924583 121749388437362772206286899
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 68 69 70 53230764339438571715620776 35764053942137193925741540 88994818281575765641362316
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [68] 68 69 76 53230764339438571715620776
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 68 71 76 31935933884433510688463373 21294830455005061027157403 53230764339438571715620776
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 68 69 71 7413609448145985241630142 24522324436287525446833231 31935933884433510688463373
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [68] [68, 68] 68 69 80 7413609448145985241630142
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68, 68] 68 77 80 6793957982931632494704745 619651465214352746925397 7413609448145985241630142
      (by norm_num) (by norm_num) (by norm_num)
      mchunk28.1
      mchunk29.1))
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 69 70 71 13163214601713938968575712 11359109834573586478257519 24522324436287525446833231
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [68] [68, 69] 69 70 80 13163214601713938968575712
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68, 69] 69 78 80 12822831717959357664552252 340382883754581304023460 13163214601713938968575712
      (by norm_num) (by norm_num) (by norm_num)
      mchunk30.1
      mchunk31.1))
      mchunk32.1))
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 71 72 76 9272274426961969154666508 12022556028043091872490895 21294830455005061027157403
      (by norm_num) (by norm_num) (by norm_num)
      mchunk33.1
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 72 73 76 6628125044266651394159344 5394430983776440478331551 12022556028043091872490895
      (by norm_num) (by norm_num) (by norm_num)
      mchunk34.1
      mchunk35.1))))
      (mSum_cell' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [69] 69 70 76 35764053942137193925741540
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [69] 69 71 76 17476605968214896021746404 18287447973922297903995136 35764053942137193925741540
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [69] 69 70 71 6377478244740741898465387 11099127723474154123281017 17476605968214896021746404
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [69] [69, 69] 69 70 79 6377478244740741898465387
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [69, 69] 69 78 79 6334042122704866490176547 43436122035875408288840 6377478244740741898465387
      (by norm_num) (by norm_num) (by norm_num)
      mchunk36.1
      mchunk37.1))
      mchunk38.1)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [69] 71 72 76 8780634425075837599460763 9506813548846460304534373 18287447973922297903995136
      (by norm_num) (by norm_num) (by norm_num)
      mchunk39.1
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [69] 72 74 76 8691528441703875203764821 815285107142585100769552 9506813548846460304534373
      (by norm_num) (by norm_num) (by norm_num)
      mchunk40.1
      mchunk41.1)))))
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 70 71 74 20338105740785642770401067 12416464415001363794523516 32754570155787006564924583
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [70] 70 71 76 20338105740785642770401067
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [70] 70 71 76 5158042270865505756168294 15180063469920137014232773 20338105740785642770401067
      (by norm_num) (by norm_num) (by norm_num)
      mchunk42.1
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [70] 71 72 76 7974871516665590428999078 7205191953254546585233695 15180063469920137014232773
      (by norm_num) (by norm_num) (by norm_num)
      mchunk43.1
      mchunk44.1)))
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 71 72 74 9879925787679172440642440 2536538627322191353881076 12416464415001363794523516
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [71] 71 72 75 9879925787679172440642440
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [71] 71 72 75 3978266968638570306086376 5901658819040602134556064 9879925787679172440642440
      (by norm_num) (by norm_num) (by norm_num)
      mchunk45.1
      mchunk46.1))
      mchunk47.1)))

theorem topNm4 : ds3BoxSum (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 4 68 0 295 [] = 5940430693001376207084695 :=
  mSum_top' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 3 4 74 5940430693001376207084695 (by norm_num) (by norm_num)
    (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 68 70 74 5564090915672935208848362 376339777328440998236333 5940430693001376207084695
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 68 69 70 3911688346522616496825716 1652402569150318712022646 5564090915672935208848362
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [68] 68 69 76 3911688346522616496825716
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 68 71 76 3911211002781848384962013 477343740768111863703 3911688346522616496825716
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 68 69 71 1369483291431562290342348 2541727711350286094619665 3911211002781848384962013
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [68] [68, 68] 68 69 80 1369483291431562290342348
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68, 68] 68 77 80 1369483291431562290342348 0 1369483291431562290342348
      (by norm_num) (by norm_num) (by norm_num)
      mchunk28.2.1
      mchunk29.2.1))
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 69 70 71 1858195501902976684023711 683532209447309410595954 2541727711350286094619665
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [68] [68, 69] 69 70 80 1858195501902976684023711
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [68, 69] 69 78 80 1858195501902976684023711 0 1858195501902976684023711
      (by norm_num) (by norm_num) (by norm_num)
      mchunk30.2.1
      mchunk31.2.1))
      mchunk32.2.1))
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 71 72 76 477343740768111863703 0 477343740768111863703
      (by norm_num) (by norm_num) (by norm_num)
      mchunk33.2.1
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [68] 72 73 76 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk34.2.1
      mchunk35.2.1))))
      (mSum_cell' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [69] 69 70 76 1652402569150318712022646
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [69] 69 71 76 1652402569150318712022646 0 1652402569150318712022646
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [69] 69 70 71 892132721373010304447266 760269847777308407575380 1652402569150318712022646
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 2 [69] [69, 69] 69 70 79 892132721373010304447266
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 1 [69, 69] 69 78 79 892132721373010304447266 0 892132721373010304447266
      (by norm_num) (by norm_num) (by norm_num)
      mchunk36.2.1
      mchunk37.2.1))
      mchunk38.2.1)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [69] 71 72 76 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk39.2.1
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [69] 72 74 76 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk40.2.1
      mchunk41.2.1)))))
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 70 71 74 295484089470962889535164 80855687857478108701169 376339777328440998236333
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [70] 70 71 76 295484089470962889535164
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [70] 70 71 76 295484089470962889535164 0 295484089470962889535164
      (by norm_num) (by norm_num) (by norm_num)
      mchunk42.2.1
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [70] 71 72 76 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk43.2.1
      mchunk44.2.1)))
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 3 [] 71 72 74 62116091126286088900878 18739596731192019800291 80855687857478108701169
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 3 [] [71] 71 72 75 62116091126286088900878
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 2 [71] 71 72 75 15239913131546725203652 46876177994739363697226 62116091126286088900878
      (by norm_num) (by norm_num) (by norm_num)
      mchunk45.2.1
      mchunk46.2.1))
      mchunk47.2.1)))

theorem topPp4 : ds3BoxSum (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 4 68 0 295 [] = 728968672121990401672 :=
  mSum_top' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 3 4 74 728968672121990401672 (by norm_num) (by norm_num)
    (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 68 70 74 728968672121990401672 0 728968672121990401672
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 68 69 70 645853134880621840575 83115537241368561097 728968672121990401672
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [68] 68 69 76 645853134880621840575
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 68 71 76 645853134880621840575 0 645853134880621840575
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 68 69 71 271328456847994421621 374524678032627418954 645853134880621840575
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [68] [68, 68] 68 69 80 271328456847994421621
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68, 68] 68 77 80 271328456847994421621 0 271328456847994421621
      (by norm_num) (by norm_num) (by norm_num)
      mchunk28.2.2.1
      mchunk29.2.2.1))
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 69 70 71 312214441338328704022 62310236694298714932 374524678032627418954
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [68] [68, 69] 69 70 80 312214441338328704022
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68, 69] 69 78 80 312214441338328704022 0 312214441338328704022
      (by norm_num) (by norm_num) (by norm_num)
      mchunk30.2.2.1
      mchunk31.2.2.1))
      mchunk32.2.2.1))
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 71 72 76 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk33.2.2.1
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 72 73 76 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk34.2.2.1
      mchunk35.2.2.1))))
      (mSum_cell' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [69] 69 70 76 83115537241368561097
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [69] 69 71 76 83115537241368561097 0 83115537241368561097
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [69] 69 70 71 83115537241368561097 0 83115537241368561097
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [69] [69, 69] 69 70 79 83115537241368561097
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [69, 69] 69 78 79 83115537241368561097 0 83115537241368561097
      (by norm_num) (by norm_num) (by norm_num)
      mchunk36.2.2.1
      mchunk37.2.2.1))
      mchunk38.2.2.1)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [69] 71 72 76 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk39.2.2.1
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [69] 72 74 76 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk40.2.2.1
      mchunk41.2.2.1)))))
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 70 71 74 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [70] 70 71 76 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [70] 70 71 76 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk42.2.2.1
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [70] 71 72 76 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk43.2.2.1
      mchunk44.2.2.1)))
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 71 72 74 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [71] 71 72 75 0
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [71] 71 72 75 0 0 0
      (by norm_num) (by norm_num) (by norm_num)
      mchunk45.2.2.1
      mchunk46.2.2.1))
      mchunk47.2.2.1)))

theorem topNp4 : ds3BoxSum (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 4 68 0 295 [] = 115829880421770529386345382 :=
  mSum_top' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 3 4 74 115829880421770529386345382 (by norm_num) (by norm_num)
    (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 68 70 74 86853842226777554547349557 28976038194992974838995825 115829880421770529386345382
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 68 69 70 53207786411474652630569886 33646055815302901916779671 86853842226777554547349557
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [68] 68 69 76 53207786411474652630569886
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 68 71 76 35090898530019310831132021 18116887881455341799437865 53207786411474652630569886
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 68 69 71 9009604081898138179210754 26081294448121172651921267 35090898530019310831132021
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [68] [68, 68] 68 69 80 9009604081898138179210754
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68, 68] 68 77 80 8596261109452286704287015 413342972445851474923739 9009604081898138179210754
      (by norm_num) (by norm_num) (by norm_num)
      mchunk28.2.2.2
      mchunk29.2.2.2))
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 69 70 71 14797995149311697374125882 11283299298809475277795385 26081294448121172651921267
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [68] [68, 69] 69 70 80 14797995149311697374125882
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [68, 69] 69 78 80 14702396452181595246963723 95598697130102127162159 14797995149311697374125882
      (by norm_num) (by norm_num) (by norm_num)
      mchunk30.2.2.2
      mchunk31.2.2.2))
      mchunk32.2.2.2))
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 71 72 76 8214849635155454604851536 9902038246299887194586329 18116887881455341799437865
      (by norm_num) (by norm_num) (by norm_num)
      mchunk33.2.2.2
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [68] 72 73 76 5892978559233781112205859 4009059687066106082380470 9902038246299887194586329
      (by norm_num) (by norm_num) (by norm_num)
      mchunk34.2.2.2
      mchunk35.2.2.2))))
      (mSum_cell' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [69] 69 70 76 33646055815302901916779671
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [69] 69 71 76 17378677038639606879770835 16267378776663295037008836 33646055815302901916779671
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [69] 69 70 71 6759115589467289652094259 10619561449172317227676576 17378677038639606879770835
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 2 [69] [69, 69] 69 70 79 6759115589467289652094259
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 1 [69, 69] 69 78 79 6748118076708881735585657 10997512758407916508602 6759115589467289652094259
      (by norm_num) (by norm_num) (by norm_num)
      mchunk36.2.2.2
      mchunk37.2.2.2))
      mchunk38.2.2.2)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [69] 71 72 76 7975550246251090828464293 8291828530412204208544543 16267378776663295037008836
      (by norm_num) (by norm_num) (by norm_num)
      mchunk39.2.2.2
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [69] 72 74 76 7911353018905499089387277 380475511506705119157266 8291828530412204208544543
      (by norm_num) (by norm_num) (by norm_num)
      mchunk40.2.2.2
      mchunk41.2.2.2)))))
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 70 71 74 19232365613220519754976316 9743672581772455084019509 28976038194992974838995825
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [70] 70 71 76 19232365613220519754976316
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [70] 70 71 76 4898465620529147353181914 14333899992691372401794402 19232365613220519754976316
      (by norm_num) (by norm_num) (by norm_num)
      mchunk42.2.2.2
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [70] 71 72 76 7823902826519062998098947 6509997166172309403695455 14333899992691372401794402
      (by norm_num) (by norm_num) (by norm_num)
      mchunk43.2.2.2
      mchunk44.2.2.2)))
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 3 [] 71 72 74 8178339902634687106478768 1565332679137767977540741 9743672581772455084019509
      (by norm_num) (by norm_num) (by norm_num)
      (mSum_cell' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 3 [] [71] 71 72 75 8178339902634687106478768
      (by norm_num) (by norm_num) rfl (by norm_num)
      (mSum_split' (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 2 [71] 71 72 75 3470416447453231739534892 4707923455181455366943876 8178339902634687106478768
      (by norm_num) (by norm_num) (by norm_num)
      mchunk45.2.2.2
      mchunk46.2.2.2))
      mchunk47.2.2.2)))

theorem totPm : totS (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) = 1945278616240456494421960169564 :=
  totS_eq (boxP false ds3GridRows tabM1 tabM2 tabM3 tabM4) 341577269641323759718145077892 1590316465016592137653744794839 13263132194103234277864009934 121749388437362772206286899 1945278616240456494421960169564
    topPm1 topPm2 topPm3 topPm4 (by norm_num)

theorem totNm : totS (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) = 6040162908722221548477946000886 :=
  totS_eq (boxN false ds3GridRows tabM1 tabM2 tabM3 tabM4) 5878764291357159900252817796250 0 161392676934368646848921119941 5940430693001376207084695 6040162908722221548477946000886
    topNm1 topNm2 topNm3 topNm4 (by norm_num)

theorem totPp : totS (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) = 3125645320654700210824118917206 :=
  totS_eq (boxP true ds3GridRows tabP1 tabP2 tabP3 tabP4) 3087247611372672705508901051359 0 38397708553058833193227464175 728968672121990401672 3125645320654700210824118917206
    topPp1 topPp2 topPp3 topPp4 (by norm_num)

theorem totNp : totS (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) = 844298423893838795780652202996 :=
  totS_eq (boxN true ds3GridRows tabP1 tabP2 tabP3 tabP4) 0 844180396120160626895514101175 2197893256398355751756439 115829880421770529386345382 844298423893838795780652202996
    topNp1 topNp2 topNp3 topNp4 (by norm_num)

theorem gridOK : ds3GridOK (gridF ds3GridRows) :=
  gridOK_of ds3GridRows gridI (ds3Loop_join _ _ _ _ gridS0 (ds3Loop_join _ _ _ _ gridS1 (ds3Loop_join _ _ _ _ gridS2 (ds3Loop_join _ _ _ _ gridS3 (ds3Loop_join _ _ _ _ gridS4 (ds3Loop_join _ _ _ _ gridS5 gridS6))))))

theorem meanM : (((((1945278616240456494421960169564 : ℕ) : ℚ) - ((6040162908722221548477946000886 : ℕ) : ℚ)) / 10 ^ 30 : ℚ) : ℝ) ≤
    ds3MeanLB (tabN false tabM1 tabM2 tabM3 tabM4) (gridF ds3GridRows) :=
  meanLB_of false ds3GridRows tabM1 tabM2 tabM3 tabM4 1945278616240456494421960169564 6040162908722221548477946000886 totPm totNm

theorem meanP : (((((3125645320654700210824118917206 : ℕ) : ℚ) - ((844298423893838795780652202996 : ℕ) : ℚ)) / 10 ^ 30 : ℚ) : ℝ) ≤
    ds3MeanLB (tabN true tabP1 tabP2 tabP3 tabP4) (gridF ds3GridRows) :=
  meanLB_of true ds3GridRows tabP1 tabP2 tabP3 tabP4 3125645320654700210824118917206 844298423893838795780652202996 totPp totNp

end Goldbach.DS3Mean
