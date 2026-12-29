import HSO

#check HSO.maximum
#check HSO.complete_case

#print axioms HSO.maximum
#print axioms HSO.complete_case
#print axioms HSO.connected_two
#print axioms HSO.IsModel.valid
#print axioms HSO.index_eq_edge_sum
#print axioms HSO.counterexample_nine

-- Check the transitive dependencies of every safe declaration, including private
-- lemmas. Share the visited set so each dependency is traversed only once.
open Lean in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`HSO).isPrefixOf mod then
      -- Lean also stores unsafe compiler artifacts for execution. These
      -- cannot be used in a proof. Start from the kernel declarations.
      for d in data.constants do
        unless d.isUnsafe do roots := roots.push d.name
      modules := modules + 1
  if roots.isEmpty then throwError "No HSO declarations found"
  let (_, audit) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for dep in audit.axioms do
    unless allowed.contains dep do throwError "Unexpected dependency {dep}"
  logInfo m!"Checked {roots.size} safe declarations from {modules} HSO modules. Axioms {audit.axioms}"
