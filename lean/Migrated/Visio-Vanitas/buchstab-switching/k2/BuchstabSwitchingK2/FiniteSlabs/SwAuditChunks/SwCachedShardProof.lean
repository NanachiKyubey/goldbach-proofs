import Lean.Elab.Term
import Lean.Util.FoldConsts

open Lean Elab Term

/-- Reuse a named lemma appearing in the proof of an imported shard theorem.
The elaborated term is a reference to the existing kernel-checked declaration. -/
elab "shardProof% " root:ident leaf:ident : term => do
  let decl ← getConstInfo (← resolveGlobalConstNoOverload root)
  let .thmInfo thm := decl | throwErrorAt root "expected a shard theorem"
  let candidates := thm.value.getUsedConstants.filter fun n => match n with | .str _ s => leaf.getId == .str .anonymous s | _ => false
  let #[name] := candidates | throwErrorAt leaf "expected one reference to {leaf}, found {candidates.size}"
  let .thmInfo _ ← getConstInfo name | throwErrorAt leaf "expected a proved lemma"
  return mkConst name

