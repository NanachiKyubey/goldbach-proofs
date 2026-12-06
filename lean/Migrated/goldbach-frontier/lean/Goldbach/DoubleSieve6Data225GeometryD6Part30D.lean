import Goldbach.DoubleSieve6Data225GeometryD6Part30DCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part30DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk150 : List (ChamberPacket 5) := [geometryD6Chunk150Packet]

theorem geometryD6Chunk150_checked : geometryD6Chunk150.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk150_misc
    geometryD6Chunk150_vertices_all geometryD6Chunk150_planes_all geometryD6Chunk150_pairs_all geometryD6Chunk150_rows_all, rfl⟩

end Goldbach.DS6.Finite
