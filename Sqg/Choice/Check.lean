/-
Check that `fixed_point_construction'` (proved from the nodes of `Sqg/Choice/` and
`Sqg/Local/`) has exactly the statement of the main node `fixed_point_construction` of
`Sqg/Skeleton/Data.lean`: the two proofs are compared by `rfl`, which type checks only if the
two statements are the same.
-/
import Sqg.Choice.Main
import Sqg.Skeleton.Data

namespace SQG

example : @fixed_point_construction' = @fixed_point_construction := rfl

end SQG

#print axioms SQG.fixed_point_construction'
