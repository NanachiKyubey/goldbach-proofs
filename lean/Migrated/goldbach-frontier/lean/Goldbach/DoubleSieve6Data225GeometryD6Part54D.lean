import Goldbach.DoubleSieve6Data225GeometryD6Part54DCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part54DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk269 : List (ChamberPacket 5) := [geometryD6Chunk269Packet]

theorem geometryD6Chunk269_checked : geometryD6Chunk269.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk269_misc
    geometryD6Chunk269_vertices_all geometryD6Chunk269_planes_all geometryD6Chunk269_pairs_all geometryD6Chunk269_rows_all, rfl⟩

end Goldbach.DS6.Finite
