import Goldbach.DoubleSieve6Data225GeometryD6Part52BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part52BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk260 : List (ChamberPacket 5) := [geometryD6Chunk260Packet]

theorem geometryD6Chunk260_checked : geometryD6Chunk260.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk260_misc
    geometryD6Chunk260_vertices_all geometryD6Chunk260_planes_all geometryD6Chunk260_pairs_all geometryD6Chunk260_rows_all, rfl⟩

end Goldbach.DS6.Finite
