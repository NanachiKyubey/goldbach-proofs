import Goldbach.DoubleSieve6Data225GeometryD6Part39ECuts
import Goldbach.DoubleSieve6Data225GeometryD6Part39EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk195 : List (ChamberPacket 5) := [geometryD6Chunk195Packet]

theorem geometryD6Chunk195_checked : geometryD6Chunk195.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk195_misc
    geometryD6Chunk195_vertices_all geometryD6Chunk195_planes_all geometryD6Chunk195_pairs_all geometryD6Chunk195_rows_all, rfl⟩

end Goldbach.DS6.Finite
