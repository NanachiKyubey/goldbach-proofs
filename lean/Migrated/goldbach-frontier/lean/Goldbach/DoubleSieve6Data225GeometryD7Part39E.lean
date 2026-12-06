import Goldbach.DoubleSieve6Data225GeometryD7Part39ECuts
import Goldbach.DoubleSieve6Data225GeometryD7Part39EVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk195 : List (ChamberPacket 6) := [geometryD7Chunk195Packet]

theorem geometryD7Chunk195_checked : geometryD7Chunk195.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk195_misc
    geometryD7Chunk195_vertices_all geometryD7Chunk195_planes_all geometryD7Chunk195_pairs_all geometryD7Chunk195_rows_all, rfl⟩

end Goldbach.DS6.Finite
