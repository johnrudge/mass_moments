module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Differential
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Tangent
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import OAI.NumberTheory.Transcendence.Geo.Point.RatPt

/-!
# Lift rational points and tangent vectors by base change

For any Cartesian arrow, contravariant on the base scheme.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {k K L R : Type} [Field k] [Field K] [Field L] [CommRing R]

lemma ratMap_injective (G : AGp (Sp k)) (q : (Sp k).pt K) :
    Function.Injective (G.ratMap q) := G.alg.ratMap_injective _

namespace Cart

variable {G H : AGp (Sp k)} {G' H' : AGp (Sp K)} {G'' : AGp (Sp L)}
variable {u : Sp k ⟶ Sp K} {v : Sp K ⟶ Sp L} {s : (Sp k).pt R} {t : (Sp K).pt R}

























variable {ι : Type*}






section Extend

variable [IsLocalRing R] (e : u.pt s = t)




end Extend

end Cart
end OAI.NumberTheory.Transcendence.AGp

/-! ## Factorization and inversion -/

namespace OAI.NumberTheory.Transcendence.AGp.Cart

variable {S T U : Scheme.{0}} {u : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U}
variable {G H : AGp S} {G' H' : AGp T} {G'' H'' : AGp U}













variable [IsIso u]






end OAI.NumberTheory.Transcendence.AGp.Cart

namespace OAI.NumberTheory.Transcendence.AGp.Cart

variable {k K : Type} [Field k] [Field K] {G : AGp (Sp k)} {G' : AGp (Sp K)}
variable {u : Sp k ⟶ Sp K} [IsIso u]







end OAI.NumberTheory.Transcendence.AGp.Cart
