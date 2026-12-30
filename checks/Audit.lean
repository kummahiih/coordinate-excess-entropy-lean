import Lean
import CoordinateEntropy

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut files : Nat := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if !(`CoordinateEntropy).isPrefixOf mod then continue
    files := files + 1
    let mut subtotal : Nat := 0
    for name in md.constNames do
      let some ci := env.find? name | throwError "absent declaration: {name}"
      if !ci.isTheorem then continue
      subtotal := subtotal + 1
      let deps ← Lean.collectAxioms name
      for ax in deps do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected dependency {ax} in {name}"
      logInfo m!"{name}  {deps}"
    logInfo m!"{mod}  checked {subtotal} theorem declarations"
    count := count + subtotal
  if count == 0 || files != 9 then throwError "unexpected import coverage: {files} modules"
  logInfo m!"PASS  {count} theorem declarations across {files} modules"
