import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150DegreeD6Group001
import Goldbach.DoubleSieve7Data150DegreeD6Group002
import Goldbach.DoubleSieve7Data150DegreeD6Group003
import Goldbach.DoubleSieve7Data150DegreeD6Group004
import Goldbach.DoubleSieve7Data150DegreeD6Group005
import Goldbach.DoubleSieve7Data150DegreeD6Group006
import Goldbach.DoubleSieve7Data150DegreeD6Group007
import Goldbach.DoubleSieve7Data150DegreeD6Group008
import Goldbach.DoubleSieve7Data150DegreeD6Group009

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Blocks : List (List (ChamberPacket 5) × ℕ) :=
  w150D6Group001 ++
  w150D6Group002 ++
  w150D6Group003 ++
  w150D6Group004 ++
  w150D6Group005 ++
  w150D6Group006 ++
  w150D6Group007 ++
  w150D6Group008 ++
  w150D6Group009

def w150D6Packets : List (ChamberPacket 5) := w150D6Blocks.flatMap Prod.fst

end Goldbach.DS7.Finite
