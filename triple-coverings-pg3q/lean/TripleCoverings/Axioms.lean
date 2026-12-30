/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Final checks. The build fails if a lower bound does not prove its fixed statement, or if a list of
axioms changes, for example because of a `sorry` or `native_decide` anywhere in a proof.
-/
import TripleCoverings.ApprovedStatement
import TripleCoverings.StatementChecks
import TripleCoverings.ApprovedStatement2
import TripleCoverings.Statement2
import TripleCoverings.Theorems
import TripleCoverings.Variants

namespace TripleCoverings

/-- `lower_bound` proves the statement approved in stage 1. -/
theorem approved : ApprovedStatement := fun q hq X _ hX 𝓑 hsize hcover =>
  lower_bound q hq X hX 𝓑 hsize hcover

/-- `lower_bound_two` proves the statement fixed at the start of stage 3. -/
theorem approved_two : ApprovedStatement2 := fun q hq X _ hX 𝓑 hsize hcover =>
  lower_bound_two q hq X hX 𝓑 hsize hcover

/-- info: 'TripleCoverings.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lower_bound

/-- info: 'TripleCoverings.approved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms approved

/-- info: 'TripleCoverings.lower_bound_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lower_bound_two

/-- info: 'TripleCoverings.approved_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms approved_two

/-- info: 'TripleCoverings.isLeast_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isLeast_one

/-- info: 'TripleCoverings.isLeast_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isLeast_two

/-- info: 'TripleCoverings.coveringNumber_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coveringNumber_one

/-- info: 'TripleCoverings.coveringNumber_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coveringNumber_two

/-- info: 'TripleCoverings.coveringNumber_36_12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coveringNumber_36_12

/-- info: 'TripleCoverings.coveringNumber_39_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coveringNumber_39_13

/-- info: 'TripleCoverings.coveringNumber_80_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coveringNumber_80_20

/-- info: 'TripleCoverings.coveringNumber_84_21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coveringNumber_84_21

/-- info: 'TripleCoverings.lower_bound_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lower_bound_family

/-- info: 'TripleCoverings.lower_bound_two_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lower_bound_two_family

-- the same lists, printed in the build output
#print axioms lower_bound
#print axioms lower_bound_two
#print axioms approved
#print axioms approved_two
#print axioms isLeast_one
#print axioms isLeast_two
#print axioms coveringNumber_one
#print axioms coveringNumber_two
#print axioms coveringNumber_36_12
#print axioms coveringNumber_39_13
#print axioms coveringNumber_80_20
#print axioms coveringNumber_84_21
#print axioms lower_bound_repeated
#print axioms lower_bound_two_repeated
#print axioms lower_bound_at_most
#print axioms lower_bound_two_at_most
#print axioms hypotheses_satisfiable
#print axioms hypotheses_satisfiable_two

end TripleCoverings
