import Goldbach.DoubleSieve6Data225GeometryD6Part56CCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part56CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk280 : List (ChamberPacket 5) := [geometryD6Chunk280Packet]

theorem geometryD6Chunk280_checked : geometryD6Chunk280.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk280_misc
    geometryD6Chunk280_vertices_all geometryD6Chunk280_planes_all geometryD6Chunk280_pairs_all geometryD6Chunk280_rows_all, rfl⟩

end Goldbach.DS6.Finite
