import Goldbach.DoubleSieve6Data225GeometryD6Part31BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part31BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk153 : List (ChamberPacket 5) := [geometryD6Chunk153Packet]

theorem geometryD6Chunk153_checked : geometryD6Chunk153.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk153_misc
    geometryD6Chunk153_vertices_all geometryD6Chunk153_planes_all geometryD6Chunk153_pairs_all geometryD6Chunk153_rows_all, rfl⟩

end Goldbach.DS6.Finite
