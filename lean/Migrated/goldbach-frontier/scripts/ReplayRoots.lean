/-
Fresh-kernel replay of named declarations.

Usage:  lean --run scripts/ReplayRoots.lean <Module> <Declaration> [<Declaration> ...]

Loads the compiled module, collects the transitive dependencies of the named declarations, refuses any
`unsafe` or `partial` dependency and any axiom other than `propext`, `Classical.choice` and `Quot.sound`,
and re-checks the whole closure in an empty kernel environment. This file is a checking tool; it is not
imported by any proof module. (`main` is marked `unsafe` because loading compiled modules requires it.)
-/
import Lean.Replay
import Lean.Util.FoldConsts

open Lean

/- Replay just the transitive proof dependencies of named declarations from a
   compiled module. Importing it supplies proof terms. The receiving kernel
   environment starts empty, and axioms are checked against an explicit list. -/
private partial def collect (env : Environment) (todo : List Name)
    (seen : Std.HashMap Name ConstantInfo) : IO (Std.HashMap Name ConstantInfo) := do
  match todo with
  | [] => return seen
  | n :: rest =>
    if seen.contains n then return ← collect env rest seen
    let some ci := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe or partial dependency {n}"
    if ci matches .axiomInfo _ then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unapproved axiom {n}"
    let extra := match ci with
      | .inductInfo info => info.all
      | .quotInfo _ => [`Eq, `Quot, `Quot.mk, `Quot.lift, `Quot.ind]
      | _ => []
    collect env (ci.getUsedConstantsAsSet.toList ++ extra ++ rest) (seen.insert n ci)

unsafe def main (args : List String) : IO Unit := do
  let mod :: roots := args | throw <| IO.userError "Expected a module and declaration names"
  if roots.isEmpty then throw <| IO.userError "Supply at least one declaration"
  initSearchPath (← findSysroot)
  withImportModules #[{module := mod.toName}] {} fun env => do
    let names := roots.map String.toName
    let deps ← collect env names {}
    let axioms := (deps.toList.filter (fun (_, ci) => ci matches .axiomInfo _)).map Prod.fst
    IO.println s!"Replaying {names.length} named declarations and their closure ({deps.size} declarations)."
    IO.println s!"Axioms in closure: {axioms.mergeSort Name.lt}"
    let checked ← (← mkEmptyEnvironment 0).replay deps
    for n in names do
      let some decl := checked.toKernelEnv.find? n | throw <| IO.userError s!"Replay omitted {n}"
      unless decl.type == deps[n]!.type do
        throw <| IO.userError s!"Type mismatch after replay for {n}"
    IO.println "All requested declarations passed fresh kernel replay."
