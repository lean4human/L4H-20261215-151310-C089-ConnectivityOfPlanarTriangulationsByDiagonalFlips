-- trureturing-ref: 6c68ec3332abb4fd8b9297abe5ca575869a141ff
import Target
import D5.S3.Geometry.PlanarTriangulation.Lawson

theorem wishpool_solution : wishpool_target_prop :=
  fun P _ => D5.S3.Geometry.PlanarTriangulation.exists_and_connected P
