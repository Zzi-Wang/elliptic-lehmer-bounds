import Lean.Replay
import Lean.Util.FoldConsts

/-!
A separate checker. No proof module imports this program.
Load private proof terms, traverse each requested theorem back to
its logical primitives and submit the closed set of declarations
to a fresh kernel. The two literal constructors are used by kernel
reduction and need not appear explicitly in the stored proof terms.
-/

open Lean

private def collectProof (env : Environment) (roots : Array Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut work := roots ++ #[``String.ofList, ``Char.ofNat, ``Eq]
  let mut seen : Std.HashMap Name ConstantInfo := {}
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    let some info := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
    if info.isUnsafe || info.isPartial then
      throw <| IO.userError s!"Unsupported declaration in dependency closure {n}"
    seen := seen.insert n info
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then work := work.push dep
    match info with
    | .inductInfo i =>
      for other in i.all do
        if !seen.contains other then work := work.push other
    | .axiomInfo _ =>
      IO.println s!"Axiom {n}"
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unauthorized proof dependency {n}"
    | _ => pure ()
    if seen.size % 25000 == 0 then IO.println s!"Visited {seen.size}"
  return seen

def main (args : List String) : IO Unit := do
  let mod :: names := args | throw <| IO.userError "Expected a module and theorem names"
  if names.isEmpty then throw <| IO.userError "No target theorems"
  let roots := names.toArray.map String.toName
  initSearchPath (← findSysroot)
  let start ← IO.monoMsNow
  IO.println s!"Lean {Lean.versionString}"
  IO.println s!"Reading {mod} with private proof terms"
  let env ← importModules #[{module := mod.toName}] {} (level := .private)
  for n in roots do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"Not a theorem {n}"
    IO.println s!"Target {n}"
  let constants ← collectProof env roots
  IO.println s!"Checking {constants.size} declarations with Lean.Kernel.Environment.replay"
  (← IO.getStdout).flush
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay constants
  for n in roots do
    let some (.thmInfo t) := checked.find? n | throw <| IO.userError s!"Missing replay result {n}"
    let some (.thmInfo orig) := env.find? n | throw <| IO.userError s!"Missing original {n}"
    unless t.type == orig.type && t.value == orig.value do
      throw <| IO.userError s!"Changed theorem {n}"
    IO.println s!"Replayed {n}"
  IO.println s!"Completed in {(← IO.monoMsNow) - start} ms"

