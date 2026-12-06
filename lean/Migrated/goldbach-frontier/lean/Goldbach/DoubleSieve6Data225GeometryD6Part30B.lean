import Goldbach.DoubleSieve6Data225GeometryD6Part30BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part30BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk148 : List (ChamberPacket 5) := [geometryD6Chunk148Packet]

theorem geometryD6Chunk148_checked : geometryD6Chunk148.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk148_misc
    geometryD6Chunk148_vertices_all geometryD6Chunk148_planes_all geometryD6Chunk148_pairs_all geometryD6Chunk148_rows_all, rfl⟩

end Goldbach.DS6.Finite
