import Goldbach.DoubleSieve6Data225GeometryD6Part38DCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part38DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk189 : List (ChamberPacket 5) := [geometryD6Chunk189Packet]

theorem geometryD6Chunk189_checked : geometryD6Chunk189.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk189_misc
    geometryD6Chunk189_vertices_all geometryD6Chunk189_planes_all geometryD6Chunk189_pairs_all geometryD6Chunk189_rows_all, rfl⟩

end Goldbach.DS6.Finite
