module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs
import OAI.NumberTheory.Transcendence.Fields.TopAuto

/-!
# Field automorphisms and conjugation of base fields
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups

open Function

variable {K L M : IntermediateField ℚ ℂ} {σ τ : GalC}

lemma galCRes_surjective : Surjective galCRes :=
  galRes_surjective.comp galCEqv.surjective

lemma resBot_surjective : Surjective resBot :=
  fun g => let ⟨σ, h⟩ := galCRes_surjective g.val; ⟨σ, Subtype.ext h⟩

lemma galCRes_mem_GK_of_le (h : K ≤ qbar) :
    galCRes σ ∈ GK K ↔ Fixes σ K := by
  refine ⟨fun hs x => ?_, fun hx => hx.galCRes_mem⟩
  let y : qbar := ⟨x, h x.property⟩
  exact (galCRes_coe σ y).symm.trans (Subtype.ext_iff.mp ((mem_GK K).mp hs y x.property))

lemma galCRes_mem_GK [NumberField K] :
    galCRes σ ∈ GK K ↔ Fixes σ K :=
  galCRes_mem_GK_of_le (nf_le_qbar K)

lemma exists_resGK [NumberField K] (g : GK K) :
    ∃ σ : GalC, ∃ h : Fixes σ K, h.resGK = g := by
  obtain ⟨σ, h⟩ := galCRes_surjective g.val
  exact ⟨σ, galCRes_mem_GK.mp (h.symm ▸ g.property), Subtype.ext h⟩

lemma fixes_qbar_iff : Fixes σ qbar ↔ galCRes σ = 1 := by
  rw [← galCRes_mem_GK_of_le le_rfl, GK_qbar, Subgroup.mem_bot]

namespace ConjugateField








variable {A : Type} [HasSigma A]






end ConjugateField
end OAI.NumberTheory.Transcendence.Groups
