module

public meta import Lean.Elab.Command
public import Mathlib.Init

/-!
# The command `open_orig`

`open_orig X` opens a namespace `X` of the original development and the corresponding namespace of
`SemialgMoments.R`; every name which has a version in `SemialgMoments.R` is hidden in `X`, so that
short names refer to the version with real parameters whenever there is one. (Purely a matter of
name resolution.)
-/

public meta section

open Lean Elab Command

namespace SemialgMoments.R

/-- The namespace of `SemialgMoments.R` corresponding to a namespace of the original files. -/
def newNamespace (n : Name) : Name :=
  if n == `OAI.NumberTheory.Transcendence.Rect then `SemialgMoments.R.Rect
  else if n == `Problem26.Thimble || n == `Problem26 then `SemialgMoments.R
  else if (`SemialgMoments).isPrefixOf n then n.replacePrefix `SemialgMoments `SemialgMoments.R
  else if (`Problem26.Thimble).isPrefixOf n then
    n.replacePrefix `Problem26.Thimble `SemialgMoments.R
  else n.replacePrefix `Problem26 `SemialgMoments.R

/-- Open an original namespace, hiding the names that have a version in `SemialgMoments.R`. -/
elab "open_orig " ids:(ppSpace colGt ident)+ : command => do
  for id in ids do
    let o := id.getId
    let n := newNamespace o
    let env ← getEnv
    let mut hidden : List Name := []
    for (m, d) in env.header.moduleNames.zip env.header.moduleData do
      if (`SemialgMoments.R).isPrefixOf m then
        for c in d.constNames do
          if n.isPrefixOf c && c != n then
            let r := c.replacePrefix n .anonymous
            if env.contains (o ++ r) then hidden := r :: hidden
    for (c, _) in env.constants.map₂.toList do
      if n.isPrefixOf c && c != n then
        let r := c.replacePrefix n .anonymous
        if env.contains (o ++ r) then hidden := r :: hidden
    modifyScope fun s => { s with openDecls := .simple o hidden :: .simple n [] :: s.openDecls }

end SemialgMoments.R
