import GBLinnikAxisHigh0All
import GBLinnikAxisHighArchiveData
open Set MeasureTheory Finset
namespace GBLinnikAxisHighArchive
open GBLinnikAxisHigh GBLinnikHighAxisActual GBLinnikGateFree GBLinnikPolygon.Batch
open GBLinnikSlabs GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem bounds0 (j : Fin 54) :
    moment (1:ℚ) (0:ℚ) (tilt 0) (82+j.val) ≤ (upper 0 j:ℝ) := match j with
  | ⟨0,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨0,by decide⟩ : Fin 54).val=82 by decide,
        show upper 0 ⟨0,by decide⟩ = 22832957332891239 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_86
  | ⟨1,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨1,by decide⟩ : Fin 54).val=83 by decide,
        show upper 0 ⟨1,by decide⟩ = 35994373228762710 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_87
  | ⟨2,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨2,by decide⟩ : Fin 54).val=84 by decide,
        show upper 0 ⟨2,by decide⟩ = 56742317048223499 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_88
  | ⟨3,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨3,by decide⟩ : Fin 54).val=85 by decide,
        show upper 0 ⟨3,by decide⟩ = 89449829381340616 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_89
  | ⟨4,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨4,by decide⟩ : Fin 54).val=86 by decide,
        show upper 0 ⟨4,by decide⟩ = 141010667039749577 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_90
  | ⟨5,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨5,by decide⟩ : Fin 54).val=87 by decide,
        show upper 0 ⟨5,by decide⟩ = 222292299007369121 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_91
  | ⟨6,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨6,by decide⟩ : Fin 54).val=88 by decide,
        show upper 0 ⟨6,by decide⟩ = 350426441033377186 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_92
  | ⟨7,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨7,by decide⟩ : Fin 54).val=89 by decide,
        show upper 0 ⟨7,by decide⟩ = 552419904434095191 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_93
  | ⟨8,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨8,by decide⟩ : Fin 54).val=90 by decide,
        show upper 0 ⟨8,by decide⟩ = 870846817138122044 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_94
  | ⟨9,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨9,by decide⟩ : Fin 54).val=91 by decide,
        show upper 0 ⟨9,by decide⟩ = 1372821965378801133 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_95
  | ⟨10,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨10,by decide⟩ : Fin 54).val=92 by decide,
        show upper 0 ⟨10,by decide⟩ = 2164146565776087808 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_96
  | ⟨11,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨11,by decide⟩ : Fin 54).val=93 by decide,
        show upper 0 ⟨11,by decide⟩ = 3411607969769121036 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_97
  | ⟨12,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨12,by decide⟩ : Fin 54).val=94 by decide,
        show upper 0 ⟨12,by decide⟩ = 5378133405312256860 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_98
  | ⟨13,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨13,by decide⟩ : Fin 54).val=95 by decide,
        show upper 0 ⟨13,by decide⟩ = 8478207103992973298 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_99
  | ⟨14,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨14,by decide⟩ : Fin 54).val=96 by decide,
        show upper 0 ⟨14,by decide⟩ = 13365231072147313236 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_100
  | ⟨15,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨15,by decide⟩ : Fin 54).val=97 by decide,
        show upper 0 ⟨15,by decide⟩ = 21069242520176882961 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_101
  | ⟨16,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨16,by decide⟩ : Fin 54).val=98 by decide,
        show upper 0 ⟨16,by decide⟩ = 33214014630777643291 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_102
  | ⟨17,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨17,by decide⟩ : Fin 54).val=99 by decide,
        show upper 0 ⟨17,by decide⟩ = 52359298956147111692 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_103
  | ⟨18,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨18,by decide⟩ : Fin 54).val=100 by decide,
        show upper 0 ⟨18,by decide⟩ = 82540343817359193408 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_104
  | ⟨19,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨19,by decide⟩ : Fin 54).val=101 by decide,
        show upper 0 ⟨19,by decide⟩ = 130118402906691543381 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_105
  | ⟨20,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨20,by decide⟩ : Fin 54).val=102 by decide,
        show upper 0 ⟨20,by decide⟩ = 205121495646440096894 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_106
  | ⟨21,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨21,by decide⟩ : Fin 54).val=103 by decide,
        show upper 0 ⟨21,by decide⟩ = 323358011137014794239 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_107
  | ⟨22,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨22,by decide⟩ : Fin 54).val=104 by decide,
        show upper 0 ⟨22,by decide⟩ = 509748639642944199406 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_108
  | ⟨23,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨23,by decide⟩ : Fin 54).val=105 by decide,
        show upper 0 ⟨23,by decide⟩ = 803578902227068522634 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_109
  | ⟨24,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨24,by decide⟩ : Fin 54).val=106 by decide,
        show upper 0 ⟨24,by decide⟩ = 1266779353362812350915 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_110
  | ⟨25,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨25,by decide⟩ : Fin 54).val=107 by decide,
        show upper 0 ⟨25,by decide⟩ = 1996978673356029668634 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_111
  | ⟨26,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨26,by decide⟩ : Fin 54).val=108 by decide,
        show upper 0 ⟨26,by decide⟩ = 3148080848691134579265 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_112
  | ⟨27,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨27,by decide⟩ : Fin 54).val=109 by decide,
        show upper 0 ⟨27,by decide⟩ = 4962703489086798603687 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_113
  | ⟨28,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨28,by decide⟩ : Fin 54).val=110 by decide,
        show upper 0 ⟨28,by decide⟩ = 7823314299832531492014 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_114
  | ⟨29,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨29,by decide⟩ : Fin 54).val=111 by decide,
        show upper 0 ⟨29,by decide⟩ = 12332843734983357410319 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_115
  | ⟨30,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨30,by decide⟩ : Fin 54).val=112 by decide,
        show upper 0 ⟨30,by decide⟩ = 19441764546781943807162 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_116
  | ⟨31,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨31,by decide⟩ : Fin 54).val=113 by decide,
        show upper 0 ⟨31,by decide⟩ = 30648422765391741239632 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_117
  | ⟨32,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨32,by decide⟩ : Fin 54).val=114 by decide,
        show upper 0 ⟨32,by decide⟩ = 48314843837652593140296 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_118
  | ⟨33,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨33,by decide⟩ : Fin 54).val=115 by decide,
        show upper 0 ⟨33,by decide⟩ = 76164576328302238598459 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_119
  | ⟨34,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨34,by decide⟩ : Fin 54).val=116 by decide,
        show upper 0 ⟨34,by decide⟩ = 120067503617778925945389 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_120
  | ⟨35,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨35,by decide⟩ : Fin 54).val=117 by decide,
        show upper 0 ⟨35,by decide⟩ = 189277038223980649513949 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_121
  | ⟨36,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨36,by decide⟩ : Fin 54).val=118 by decide,
        show upper 0 ⟨36,by decide⟩ = 298380461984864212807991 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_122
  | ⟨37,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨37,by decide⟩ : Fin 54).val=119 by decide,
        show upper 0 ⟨37,by decide⟩ = 470373484970461331838272 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_123
  | ⟨38,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨38,by decide⟩ : Fin 54).val=120 by decide,
        show upper 0 ⟨38,by decide⟩ = 741507047390862842291395 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_124
  | ⟨39,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨39,by decide⟩ : Fin 54).val=121 by decide,
        show upper 0 ⟨39,by decide⟩ = 1168927924071388194224124 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_125
  | ⟨40,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨40,by decide⟩ : Fin 54).val=122 by decide,
        show upper 0 ⟨40,by decide⟩ = 1842723540499953882631525 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_126
  | ⟨41,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨41,by decide⟩ : Fin 54).val=123 by decide,
        show upper 0 ⟨41,by decide⟩ = 2904909684153669530294349 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_127
  | ⟨42,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨42,by decide⟩ : Fin 54).val=124 by decide,
        show upper 0 ⟨42,by decide⟩ = 4579363147876350195447235 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_128
  | ⟨43,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨43,by decide⟩ : Fin 54).val=125 by decide,
        show upper 0 ⟨43,by decide⟩ = 7219008203429781403127525 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_129
  | ⟨44,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨44,by decide⟩ : Fin 54).val=126 by decide,
        show upper 0 ⟨44,by decide⟩ = 11380202390228434596823697 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_130
  | ⟨45,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨45,by decide⟩ : Fin 54).val=127 by decide,
        show upper 0 ⟨45,by decide⟩ = 17939999899297894312741644 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_131
  | ⟨46,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨46,by decide⟩ : Fin 54).val=128 by decide,
        show upper 0 ⟨46,by decide⟩ = 28281008136202857172209648 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_132
  | ⟨47,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨47,by decide⟩ : Fin 54).val=129 by decide,
        show upper 0 ⟨47,by decide⟩ = 44582799647847405031411150 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_133
  | ⟨48,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨48,by decide⟩ : Fin 54).val=130 by decide,
        show upper 0 ⟨48,by decide⟩ = 70281300258732876725516554 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_134
  | ⟨49,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨49,by decide⟩ : Fin 54).val=131 by decide,
        show upper 0 ⟨49,by decide⟩ = 110792978571875878821742480 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_135
  | ⟨50,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨50,by decide⟩ : Fin 54).val=132 by decide,
        show upper 0 ⟨50,by decide⟩ = 174656474135208037620609368 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_136
  | ⟨51,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨51,by decide⟩ : Fin 54).val=133 by decide,
        show upper 0 ⟨51,by decide⟩ = 275332285046862070016426609 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_137
  | ⟨52,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨52,by decide⟩ : Fin 54).val=134 by decide,
        show upper 0 ⟨52,by decide⟩ = 434039834849985837789546323 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_138
  | ⟨53,h⟩ => by
      rw [show tilt 0 = (22:ℚ)/20 by norm_num [tilt],
        show 82+(⟨53,by decide⟩ : Fin 54).val=135 by decide,
        show upper 0 ⟨53,by decide⟩ = 684229886823982745202254916 by decide]
      simpa only [Nat.cast_ofNat] using axisMoment0_139
  | ⟨j+54,h⟩ => False.elim (by omega)
end GBLinnikAxisHighArchive
