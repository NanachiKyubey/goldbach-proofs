import Goldbach.DoubleSieve6Data225GeometryD6Part37BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part37BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk182 : List (ChamberPacket 5) := [geometryD6Chunk182Packet]

theorem geometryD6Chunk182_checked : geometryD6Chunk182.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk182_misc
    geometryD6Chunk182_vertices_all geometryD6Chunk182_planes_all geometryD6Chunk182_pairs_all geometryD6Chunk182_rows_all, rfl⟩

end Goldbach.DS6.Finite
