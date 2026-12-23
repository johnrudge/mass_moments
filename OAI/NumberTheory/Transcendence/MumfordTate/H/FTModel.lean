module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.EtFieldPath
public import Mathlib.RingTheory.Bezout
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import OAI.NumberTheory.Transcendence.Shared.UnramExt
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import OAI.NumberTheory.Transcendence.Shared.TateAlgebra
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.RingTheory.Henselian
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Colimit.DirectLimit
public import OAI.NumberTheory.Transcendence.Geo.Deligne.SnPair
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Point
import OAI.NumberTheory.Transcendence.Geo.An.SmoothLift
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Point.AChart
import OAI.NumberTheory.Transcendence.Deep.Absolute.Center
import OAI.NumberTheory.Transcendence.Arith.Local.Adic

/-!
# From finite colours to finiteness via SNC coordinates

A model over a subring of ℚ. Only the subterminal nature of its base
(i.e. maps into it are unique when they exist) is used.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.FT

variable {S X : Scheme.{0}} {R : Type} [CommRing R]

public structure Model (X : Scheme.{0}) (R : Type) [CommRing R] where
  thin (B : Type) [CommRing B] (x y : (Sp R).pt B) : x = y
  pair : SnPair (Sp R)
  j : X ⟶ pair.bar.X
  inj (B : Type) [CommRing B] : Function.Injective (j.pt (A := B))
  crit {B : Type} [CommRing B] (i : ℚ →+* B) (x : pair.bar.X.pt B) :
    x ∈ Set.range j.pt ↔ ∀ l, (pair.D l).eval x = ⊤

namespace Model

variable (M : Model X R)

abbrev Y := M.pair.bar.X
abbrev π : M.Y ⟶ Sp R := M.pair.bar.π

structure Chart (x : M.Y) where
  I : Type
  [fin : Finite I]
  z : I → M.Y.Raw
  reg (i) : M.Y.RegAt x (z i)
  coord : M.π.Chart x (fun i => z i x)
  coordD : {l // x ∈ (M.pair.D l).support} → I
  stalk (l) : (M.pair.D l.val).stalk x = Ideal.span {z (coordD l) x}

attribute [instance] Chart.fin

lemma chart (x : M.Y) : Nonempty (M.Chart x) := by
  obtain ⟨w,c,d⟩ := M.pair.snc.coord x
  obtain ⟨u,h⟩ := c.exists_chart
  choose z reg eq using fun i => M.Y.exists_regAt (Sum.elim w u i)
  rw [← funext eq] at h
  exact ⟨⟨_, z, reg, h, Sum.inl, fun l => by rw [d l,eq]; rfl⟩⟩

namespace Chart

variable {M} {x : M.Y} (C : M.Chart x)
    {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B]

lemma eval (y : M.Y.pt A) (hy : y.support = x) (l : {l // x ∈ (M.pair.D l).support}) :
    (M.pair.D l.val).eval y = Ideal.span {y.eval (C.z (C.coordD l))} := by
  rw [Scheme.IdealSheafData.eval_eq' _ _ x hy, C.stalk l,
    Ideal.map_span, Set.image_singleton, y.eval_def' x hy]

def border (i : C.I) : Prop := i ∈ Set.range C.coordD

lemma mem_range (y : M.Y.pt A) (hy : y.support = x) (f : A →+* B) (b : ℚ →+* B) :
    y.map f ∈ Set.range M.j.pt ↔
      ∀ i, C.border i → IsUnit (f (y.eval (C.z i))) := by
  have h (l : {l // x ∈ (M.pair.D l).support}) :
      (M.pair.D l.val).eval (y.map f) = ⊤ ↔ IsUnit (f (y.eval (C.z (C.coordD l)))) := by
    rw [Scheme.IdealSheafData.eval_map, C.eval y hy l,
      Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
  rw [M.crit b]
  constructor
  · rintro p i ⟨l,rfl⟩
    exact (h l).mp (p _)
  · intro p l
    by_cases e : x ∈ (M.pair.D l).support
    · exact (h ⟨l,e⟩).mpr (p _ (Set.mem_range_self _))
    · have : (M.pair.D l).eval y = ⊤ := by
        by_contra ne
        exact e (hy ▸ ((M.pair.D l).eval_ne_top_iff y).mp ne)
      rw [Scheme.IdealSheafData.eval_map, this, Ideal.map_top]

variable {k : Type} [Field k]

lemma zero (z : M.Y.pt k) (e : z.support = x) : ∀ i, C.border i → z.eval (C.z i) = 0 := by
  rintro i ⟨l,rfl⟩
  have h := ((M.pair.D l.val).eval_ne_top_iff z).mpr (by rw [e]; exact l.property)
  rwa [C.eval z e l, Ne, Ideal.span_singleton_eq_top, isUnit_iff_ne_zero, not_not] at h

lemma ext {p : A →+* k} [IsLocalHom p] {y y' : M.Y.pt A}
    (hy : y.support = x) (same : y.map p = y'.map p)
    (eq : ∀ i, y.eval (C.z i) = y'.eval (C.z i)) : y = y' :=
  C.coord.ext_local C.z hy same (M.thin ..) eq

lemma lift {T : Type} [CommRing T] [HenselianLocalRing T]
    (z : M.Y.pt k) (e : z.support = x) (p : T →+* k) [IsLocalHom p]
    (surj : Function.Surjective p) (base : R →+* T)
    (u : C.I → T) (hu : ∀ i, p (u i) = z.eval (C.z i)) :
    ∃ y : M.Y.pt T, y.map p = z ∧ ∀ i, y.eval (C.z i) = u i := by
  obtain ⟨U,hx,a,_,_,ha⟩ := C.coord.exists_affineSpace_raw C.z C.reg
  obtain ⟨z,rfl⟩ : ∃ z', U.ι.pt z' = z :=
    ⟨_, z.pt_lift _ (by rw [e]; exact ⟨⟨x,hx⟩, rfl⟩)⟩
  have he : a.pt z = (AffineSpace.pt (Sp.pt base) u).map p := by
    rw [AffineSpace.pt_map]
    apply AffineSpace.pt_ext_raw (M.thin ..)
    intro i
    rw [Scheme.pt.eval_pt, ha, ← Scheme.pt.eval_pt, ← hu,
      AffineSpace.eval_raw, AffineSpace.ptCoord_pt]
    rfl
  obtain ⟨y,hy,eq⟩ := (a.smoothAt _).exists_lift_henselian surj he
  refine ⟨U.ι.pt y, by rw [← Scheme.pt.pt_map, hy], fun i => ?_⟩
  rw [Scheme.pt.eval_pt, ← ha, ← Scheme.pt.eval_pt, eq,
    AffineSpace.eval_raw, AffineSpace.ptCoord_pt]

/-- Gives an interior point over B, via parameters over A. -/
def Gives (z : M.Y.pt k) (p : A →+* k) (f : A →+* B)
    (u : C.I → A) (w : X.pt B) : Prop :=
  ∃ y : M.Y.pt A, y.map p = z ∧ (∀ i, y.eval (C.z i) = u i) ∧ M.j.pt w = y.map f

lemma exists_gives {T : Type} [CommRing T] [HenselianLocalRing T]
    (z : M.Y.pt k) (e : z.support = x) (p : T →+* k) [IsLocalHom p]
    (surj : Function.Surjective p) (base : R →+* T)
    (f : T →+* B) (base' : ℚ →+* B)
    (u : C.I → T) (hu : ∀ i, p (u i) = z.eval (C.z i))
    (unit : ∀ i, C.border i → IsUnit (f (u i))) :
    ∃ w, C.Gives z p f u w := by
  obtain ⟨y,rfl,hy⟩ := C.lift z e p surj base u hu
  rw [Scheme.pt.support_map] at e
  obtain ⟨w,h⟩ := (C.mem_range y e f base').mpr (fun i => by rw [hy]; exact unit i)
  exact ⟨w,y,rfl,hy,h⟩

variable {C} {z : M.Y.pt k} {p : A →+* k} {f : A →+* B}
    {u : C.I → A} {w : X.pt B}

lemma Gives.unique [IsLocalHom p] {w' : X.pt B}
    (h : C.Gives z p f u w) (h' : C.Gives z p f u w') (e : z.support = x) : w = w' := by
  obtain ⟨y,rfl,v,g⟩ := h
  obtain ⟨y',same,v',g'⟩ := h'
  rw [Scheme.pt.support_map] at e
  apply M.inj
  rw [g,g', C.ext e same.symm (fun i => by rw [v,v'])]

lemma Gives.map (h : C.Gives z p f u w)
    {A' B' : Type} [CommRing A'] [IsLocalRing A'] [CommRing B']
    {p' : A' →+* k} {f' : A' →+* B'} {u' : C.I → A'}
    (a : A →+* A') [IsLocalHom a] (b : B →+* B') (s : k →+* k)
    (hp : p'.comp a = s.comp p) (hf : f'.comp a = b.comp f)
    (hz : z.map s = z) (hu : ∀ i, a (u i) = u' i) :
    C.Gives z p' f' u' (w.map b) := by
  obtain ⟨y,hy,v,g⟩ := h
  refine ⟨y.map a, ?_, fun i => by rw [Scheme.pt.eval_map,v,hu], ?_⟩
  · rw [Scheme.pt.map_map, hp, ← Scheme.pt.map_map, hy, hz]
  · rw [Scheme.pt.pt_map, g, Scheme.pt.map_map, Scheme.pt.map_map, hf]

end Chart

open Arith.Local IsLocalRing

variable {K : Type} [NormedField K] [IsUltrametricDist K]
    {ℓ : ℕ}



namespace Chart

variable {M} {x : M.Y} (C : M.Chart x)
    (z : M.Y.pt (res K))


variable {F} {z}


variable (e : z.support = x) [CharZero K]


variable [CompleteSpace K]
     (base : R →+* integers K)

include e base


variable [IsAlgClosed K] [NeZero ℓ]

include C


end Chart



end Model

end OAI.NumberTheory.Transcendence.MumfordTate.H.FT
