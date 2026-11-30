import GBLinnikAxisHigh1All
import GBLinnikAxisHighArchiveData
open Set MeasureTheory Finset
namespace GBLinnikAxisHighArchive
open GBLinnikAxisHigh GBLinnikHighAxisActual GBLinnikGateFree GBLinnikPolygon.Batch
open GBLinnikSlabs GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem bounds1 (j : Fin 54) :
    moment (1:ℚ) (0:ℚ) (tilt 1) (82+j.val) ≤ (upper 1 j:ℝ) := match j with
  | ⟨0,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨0,by decide⟩ : Fin 54).val=82 by decide,
        show upper 1 ⟨0,by decide⟩ = 51665768744396630661783 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_86
  | ⟨1,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨1,by decide⟩ : Fin 54).val=83 by decide,
        show upper 1 ⟨1,by decide⟩ = 97169771261898601398993 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_87
  | ⟨2,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨2,by decide⟩ : Fin 54).val=84 by decide,
        show upper 1 ⟨2,by decide⟩ = 182750875029100636554135 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_88
  | ⟨3,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨3,by decide⟩ : Fin 54).val=85 by decide,
        show upper 1 ⟨3,by decide⟩ = 343706503475094626283716 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_89
  | ⟨4,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨4,by decide⟩ : Fin 54).val=86 by decide,
        show upper 1 ⟨4,by decide⟩ = 646421859880363829910706 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_90
  | ⟨5,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨5,by decide⟩ : Fin 54).val=87 by decide,
        show upper 1 ⟨5,by decide⟩ = 1215750114432930342618424 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_91
  | ⟨6,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨6,by decide⟩ : Fin 54).val=88 by decide,
        show upper 1 ⟨6,by decide⟩ = 2286507360735689564530284 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_92
  | ⟨7,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨7,by decide⟩ : Fin 54).val=89 by decide,
        show upper 1 ⟨7,by decide⟩ = 4300321133911498088415034 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_93
  | ⟨8,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨8,by decide⟩ : Fin 54).val=90 by decide,
        show upper 1 ⟨8,by decide⟩ = 8087777092839515511722603 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_94
  | ⟨9,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨9,by decide⟩ : Fin 54).val=91 by decide,
        show upper 1 ⟨9,by decide⟩ = 15210989195116922292782779 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_95
  | ⟨10,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨10,by decide⟩ : Fin 54).val=92 by decide,
        show upper 1 ⟨10,by decide⟩ = 28607884420901173696418447 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_96
  | ⟨11,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨11,by decide⟩ : Fin 54).val=93 by decide,
        show upper 1 ⟨11,by decide⟩ = 53803933494500815703012264 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_97
  | ⟨12,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨12,by decide⟩ : Fin 54).val=94 by decide,
        show upper 1 ⟨12,by decide⟩ = 101191098820493535855822001 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_98
  | ⟨13,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨13,by decide⟩ : Fin 54).val=95 by decide,
        show upper 1 ⟨13,by decide⟩ = 190313938320986535196322698 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_99
  | ⟨14,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨14,by decide⟩ : Fin 54).val=96 by decide,
        show upper 1 ⟨14,by decide⟩ = 357930643523799269985547259 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_100
  | ⟨15,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨15,by decide⟩ : Fin 54).val=97 by decide,
        show upper 1 ⟨15,by decide⟩ = 673173739674735999368043747 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_101
  | ⟨16,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨16,by decide⟩ : Fin 54).val=98 by decide,
        show upper 1 ⟨16,by decide⟩ = 1266063389617266557101297459 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_102
  | ⟨17,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨17,by decide⟩ : Fin 54).val=99 by decide,
        show upper 1 ⟨17,by decide⟩ = 2381133446030770776257692822 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_103
  | ⟨18,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨18,by decide⟩ : Fin 54).val=100 by decide,
        show upper 1 ⟨18,by decide⟩ = 4478288002246336750662724713 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_104
  | ⟨19,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨19,by decide⟩ : Fin 54).val=101 by decide,
        show upper 1 ⟨19,by decide⟩ = 8422486133439611071486899831 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_105
  | ⟨20,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨20,by decide⟩ : Fin 54).val=102 by decide,
        show upper 1 ⟨20,by decide⟩ = 15840489185242086070378811558 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_106
  | ⟨21,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨21,by decide⟩ : Fin 54).val=103 by decide,
        show upper 1 ⟨21,by decide⟩ = 29791808932940231800406301711 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_107
  | ⟨22,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨22,by decide⟩ : Fin 54).val=104 by decide,
        show upper 1 ⟨22,by decide⟩ = 56030585238010827376353599824 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_108
  | ⟨23,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨23,by decide⟩ : Fin 54).val=105 by decide,
        show upper 1 ⟨23,by decide⟩ = 105378847224422083279010496823 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_109
  | ⟨24,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨24,by decide⟩ : Fin 54).val=106 by decide,
        show upper 1 ⟨24,by decide⟩ = 198189995610009529741221904199 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_110
  | ⟨25,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨25,by decide⟩ : Fin 54).val=107 by decide,
        show upper 1 ⟨25,by decide⟩ = 372743443247612022118687949852 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_111
  | ⟨26,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨26,by decide⟩ : Fin 54).val=108 by decide,
        show upper 1 ⟨26,by decide⟩ = 701032734051225164681498310349 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_112
  | ⟨27,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨27,by decide⟩ : Fin 54).val=109 by decide,
        show upper 1 ⟨27,by decide⟩ = 1318458857195427632322101206402 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_113
  | ⟨28,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨28,by decide⟩ : Fin 54).val=110 by decide,
        show upper 1 ⟨28,by decide⟩ = 2479675589571043761263767684785 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_114
  | ⟨29,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨29,by decide⟩ : Fin 54).val=111 by decide,
        show upper 1 ⟨29,by decide⟩ = 4663619949881456690875890297220 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_115
  | ⟨30,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨30,by decide⟩ : Fin 54).val=112 by decide,
        show upper 1 ⟨30,by decide⟩ = 8771046958140256943233051553297 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_116
  | ⟨31,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨31,by decide⟩ : Fin 54).val=113 by decide,
        show upper 1 ⟨31,by decide⟩ = 16496040751202574483481890354957 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_117
  | ⟨32,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨32,by decide⟩ : Fin 54).val=114 by decide,
        show upper 1 ⟨32,by decide⟩ = 31024729631940303726557428315533 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_118
  | ⟨33,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨33,by decide⟩ : Fin 54).val=115 by decide,
        show upper 1 ⟨33,by decide⟩ = 58349385967953724988194800555150 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_119
  | ⟨34,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨34,by decide⟩ : Fin 54).val=116 by decide,
        show upper 1 ⟨34,by decide⟩ = 109739903722871699409538749462984 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_120
  | ⟨35,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨35,by decide⟩ : Fin 54).val=117 by decide,
        show upper 1 ⟨35,by decide⟩ = 206392000006979759456453863807597 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_121
  | ⟨36,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨36,by decide⟩ : Fin 54).val=118 by decide,
        show upper 1 ⟨36,by decide⟩ = 388169264066914466318071114406999 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_122
  | ⟨37,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨37,by decide⟩ : Fin 54).val=119 by decide,
        show upper 1 ⟨37,by decide⟩ = 730044660457549039810487104767654 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_123
  | ⟨38,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨38,by decide⟩ : Fin 54).val=120 by decide,
        show upper 1 ⟨38,by decide⟩ = 1373022687796057736612258617015550 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_124
  | ⟨39,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨39,by decide⟩ : Fin 54).val=121 by decide,
        show upper 1 ⟨39,by decide⟩ = 2582295855706408718544101217759424 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_125
  | ⟨40,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨40,by decide⟩ : Fin 54).val=122 by decide,
        show upper 1 ⟨40,by decide⟩ = 4856621777388206136679411880172542 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_126
  | ⟨41,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨41,by decide⟩ : Fin 54).val=123 by decide,
        show upper 1 ⟨41,by decide⟩ = 9134032816758303647472961270841193 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_127
  | ⟨42,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨42,by decide⟩ : Fin 54).val=124 by decide,
        show upper 1 ⟨42,by decide⟩ = 17178722025680334016964001793576760 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_128
  | ⟨43,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨43,by decide⟩ : Fin 54).val=125 by decide,
        show upper 1 ⟨43,by decide⟩ = 32308674202938703803024142462254293 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_129
  | ⟨44,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨44,by decide⟩ : Fin 54).val=126 by decide,
        show upper 1 ⟨44,by decide⟩ = 60764149230146057604206102018610791 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_130
  | ⟨45,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨45,by decide⟩ : Fin 54).val=127 by decide,
        show upper 1 ⟨45,by decide⟩ = 114281440596148644110366512573230796 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_131
  | ⟨46,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨46,by decide⟩ : Fin 54).val=128 by decide,
        show upper 1 ⟨46,by decide⟩ = 214933440693751872949504063134340514 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_132
  | ⟨47,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨47,by decide⟩ : Fin 54).val=129 by decide,
        show upper 1 ⟨47,by decide⟩ = 404233475593262026124306509699029610 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_133
  | ⟨48,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨48,by decide⟩ : Fin 54).val=130 by decide,
        show upper 1 ⟨48,by decide⟩ = 760257232484507607304486881074738874 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_134
  | ⟨49,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨49,by decide⟩ : Fin 54).val=131 by decide,
        show upper 1 ⟨49,by decide⟩ = 1429844618129972361915179533764472971 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_135
  | ⟨50,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨50,by decide⟩ : Fin 54).val=132 by decide,
        show upper 1 ⟨50,by decide⟩ = 2689163015672993901989588892591667363 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_136
  | ⟨51,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨51,by decide⟩ : Fin 54).val=133 by decide,
        show upper 1 ⟨51,by decide⟩ = 5057610899232770579415211687976421752 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_137
  | ⟨52,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨52,by decide⟩ : Fin 54).val=134 by decide,
        show upper 1 ⟨52,by decide⟩ = 9512040682902432628487361305149427713 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_138
  | ⟨53,h⟩ => by
      rw [show tilt 1 = (26:ℚ)/20 by norm_num [tilt],
        show 82+(⟨53,by decide⟩ : Fin 54).val=135 by decide,
        show upper 1 ⟨53,by decide⟩ = 17889655759583332628731140285209791857 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment1_139
  | ⟨j+54,h⟩ => False.elim (by omega)
end GBLinnikAxisHighArchive
