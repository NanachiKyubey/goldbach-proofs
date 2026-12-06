import Goldbach.DoubleSieve6Data225GeometryD6Part47CCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part47CVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk235 : List (ChamberPacket 5) := [geometryD6Chunk235Packet]

theorem geometryD6Chunk235_checked : geometryD6Chunk235.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk235_misc
    geometryD6Chunk235_vertices_all geometryD6Chunk235_planes_all geometryD6Chunk235_pairs_all geometryD6Chunk235_rows_all, rfl⟩

end Goldbach.DS6.Finite
