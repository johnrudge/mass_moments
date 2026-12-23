module

public meta import Lean.Elab.Command
public import Mathlib.Init

/-!
# The command `open_orig`

`open_orig X` opens a namespace `X` of the original development and the corresponding namespace of
`SemialgMoments.K`; every name which has a version in `SemialgMoments.K` is hidden in `X`, so that
short names refer to the version with parameters in `k` whenever there is one. (Purely a matter of
name resolution.)
-/

public meta section

open Lean Elab Command

namespace SemialgMoments.K

/-- The namespace of `SemialgMoments.K` corresponding to a namespace of the original files. -/
def newNamespace (n : Name) : Name :=
  if n == `OAI.NumberTheory.Transcendence.Rect then `SemialgMoments.K.Rect
  else if n == `Problem26.Thimble || n == `Problem26 then `SemialgMoments.K
  else if (`SemialgMoments).isPrefixOf n then n.replacePrefix `SemialgMoments `SemialgMoments.K
  else if (`Problem26.Thimble).isPrefixOf n then
    n.replacePrefix `Problem26.Thimble `SemialgMoments.K
  else n.replacePrefix `Problem26 `SemialgMoments.K

/-- Open an original namespace, hiding the names that have a version in `SemialgMoments.K`. -/
elab "open_orig " ids:(ppSpace colGt ident)+ : command => do
  for id in ids do
    let o := id.getId
    let n := newNamespace o
    let env ← getEnv
    let mut hidden : List Name := []
    for (m, d) in env.header.moduleNames.zip env.header.moduleData do
      if (`SemialgMoments.K).isPrefixOf m then
        for c in d.constNames do
          if n.isPrefixOf c && c != n then
            let r := c.replacePrefix n .anonymous
            if env.contains (o ++ r) then hidden := r :: hidden
    for (c, _) in env.constants.map₂.toList do
      if n.isPrefixOf c && c != n then
        let r := c.replacePrefix n .anonymous
        if env.contains (o ++ r) then hidden := r :: hidden
    modifyScope fun s => { s with openDecls := .simple o hidden :: .simple n [] :: s.openDecls }

end SemialgMoments.K
