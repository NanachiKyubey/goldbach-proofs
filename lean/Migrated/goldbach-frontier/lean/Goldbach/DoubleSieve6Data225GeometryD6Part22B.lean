import Goldbach.DoubleSieve6Data225GeometryD6Part22BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part22BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk108 : List (ChamberPacket 5) := [geometryD6Chunk108Packet]

theorem geometryD6Chunk108_checked : geometryD6Chunk108.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk108_misc
    geometryD6Chunk108_vertices_all geometryD6Chunk108_planes_all geometryD6Chunk108_pairs_all geometryD6Chunk108_rows_all, rfl⟩

end Goldbach.DS6.Finite
