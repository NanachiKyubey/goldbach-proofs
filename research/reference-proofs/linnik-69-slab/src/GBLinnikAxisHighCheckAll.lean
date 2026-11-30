import GBLinnikAxisHighArchiveBlock0
import GBLinnikAxisHighArchiveBlock1
import GBLinnikAxisHighArchiveBlock2
import GBLinnikAxisHighArchiveBlock3
import GBLinnikAxisHighArchiveBlock4
import GBLinnikAxisHighArchiveBlock5
import GBLinnikAxisHighArchiveBlock6
import GBLinnikAxisHighArchiveBlock7
open Set MeasureTheory Finset
namespace GBLinnikAxisHighArchive
open GBLinnikHighAxisActual GBLinnikGateFree GBLinnikPolygon.Batch
open GBLinnikSlabs GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem check_all (i : Fin 64) : check i := match i with
  | ⟨0,_⟩ => checked0
  | ⟨1,_⟩ => checked1
  | ⟨2,_⟩ => checked2
  | ⟨3,_⟩ => checked3
  | ⟨4,_⟩ => checked4
  | ⟨5,_⟩ => checked5
  | ⟨6,_⟩ => checked6
  | ⟨7,_⟩ => checked7
  | ⟨8,_⟩ => checked8
  | ⟨9,_⟩ => checked9
  | ⟨10,_⟩ => checked10
  | ⟨11,_⟩ => checked11
  | ⟨12,_⟩ => checked12
  | ⟨13,_⟩ => checked13
  | ⟨14,_⟩ => checked14
  | ⟨15,_⟩ => checked15
  | ⟨16,_⟩ => checked16
  | ⟨17,_⟩ => checked17
  | ⟨18,_⟩ => checked18
  | ⟨19,_⟩ => checked19
  | ⟨20,_⟩ => checked20
  | ⟨21,_⟩ => checked21
  | ⟨22,_⟩ => checked22
  | ⟨23,_⟩ => checked23
  | ⟨24,_⟩ => checked24
  | ⟨25,_⟩ => checked25
  | ⟨26,_⟩ => checked26
  | ⟨27,_⟩ => checked27
  | ⟨28,_⟩ => checked28
  | ⟨29,_⟩ => checked29
  | ⟨30,_⟩ => checked30
  | ⟨31,_⟩ => checked31
  | ⟨32,_⟩ => checked32
  | ⟨33,_⟩ => checked33
  | ⟨34,_⟩ => checked34
  | ⟨35,_⟩ => checked35
  | ⟨36,_⟩ => checked36
  | ⟨37,_⟩ => checked37
  | ⟨38,_⟩ => checked38
  | ⟨39,_⟩ => checked39
  | ⟨40,_⟩ => checked40
  | ⟨41,_⟩ => checked41
  | ⟨42,_⟩ => checked42
  | ⟨43,_⟩ => checked43
  | ⟨44,_⟩ => checked44
  | ⟨45,_⟩ => checked45
  | ⟨46,_⟩ => checked46
  | ⟨47,_⟩ => checked47
  | ⟨48,_⟩ => checked48
  | ⟨49,_⟩ => checked49
  | ⟨50,_⟩ => checked50
  | ⟨51,_⟩ => checked51
  | ⟨52,_⟩ => checked52
  | ⟨53,_⟩ => checked53
  | ⟨54,_⟩ => checked54
  | ⟨55,_⟩ => checked55
  | ⟨56,_⟩ => checked56
  | ⟨57,_⟩ => checked57
  | ⟨58,_⟩ => checked58
  | ⟨59,_⟩ => checked59
  | ⟨60,_⟩ => checked60
  | ⟨61,_⟩ => checked61
  | ⟨62,_⟩ => checked62
  | ⟨63,_⟩ => checked63
  | ⟨j+64,h⟩ => False.elim (by omega)
end GBLinnikAxisHighArchive
