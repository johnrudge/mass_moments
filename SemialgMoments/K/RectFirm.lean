module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Firm
public import SemialgMoments.K.Base
public import SemialgMoments.K.RectReady

/-! Version with parameters in `k` (`SA kk` in place of `SA ∅`, `KR` or `Qb` in place of rational or algebraic
coefficients) of the relevant part of `OAI.NumberTheory.Transcendence.MumfordTate.KZ.Firm`. -/

@[expose] public section
noncomputable section

variable [SemialgMoments.K.Coeff]

open OAI.NumberTheory.Transcendence
open_orig OAI.NumberTheory.Transcendence.Rect
namespace SemialgMoments.K.Rect

open Set Filter Topology

open Polynomial

variable {p : ℝ[X]} {b : ℝ}

/-! ## Polynomials of bounded degree -/

variable {d : ℕ}

section

variable {A : Type*} [TopologicalSpace A] {a : A → (Fin (d+1) → ℝ)} {x : A → ℝ}

end

variable {n : ℕ}

lemma Gate.packed_root {a : BoxSpace n → (Fin (d+1) → ℝ)} {y : BoxSpace n → ℝ}
    (ha : ∀ i, Gate (fun x => a x i)) (hy : ContinuousOn y tile)
    (h : ∀ x ∈ tile, (packed (a x)).eval (y x) = 0 ∧
      (derivative (packed (a x))).eval (y x) ≠ 0) :
    Gate y := by
  let P : MvPolynomial (Option (Fin (d+1))) KR :=
    ∑ i, MvPolynomial.X (some i) * MvPolynomial.X none ^ i.val
  refine Gate.root _ ha hy P (fun x hx => ?_)
  have he :
      (fun z : ℝ => MvPolynomial.aeval (fun i => i.elim z (a x)) P) =
      (fun z => (packed (a x)).eval z) := by
    funext z
    simp [P, packed, eval_finsetSum]
  rw [he]
  simpa only [Polynomial.deriv] using h x hx

lemma Gate.packed_one {a : BoxSpace n → (Fin (d+1) → ℝ)}
    (ha : ∀ i, Gate (fun x => a x i)) :
    Gate (fun x => (packed (a x)).eval 1) := by
  simp [packed, eval_finsetSum]
  exact Gate.sum (fun i _ => ha i)

lemma ready_packed_secure {a : BoxSpace n → (Fin (d+1) → ℝ)}
    (ha : ∀ i, Gate (fun x => a x i)) (hne : ∀ x ∈ tile, packed (a x) ≠ 0)
    {y : BoxSpace n → ℝ} {c C : ℝ} (hc : 0 < c)
    (hy : ∀ x ∈ box, y x ∈ Icc c C ∧ Secure (packed (a x)) (y x)) :
    Ready y := by
  have hcont : ContinuousOn a tile := continuousOn_pi.mpr fun i => (ha i).cont
  have he : ∀ x ∈ tile, ∃ z ∈ Icc c C, Secure (packed (a x)) z :=
    from_box (p := fun v => ∃ z ∈ Icc c C, Secure (packed v) z)
      hcont (closed_has_secure isCompact_Icc) fun x hx => ⟨_, hy x hx⟩
  choose! z hz hs using he
  have hp (x) (hx : x ∈ tile) : 0 < z x := hc.trans_le (hz x hx).1
  have hu (x) (hx : x ∈ tile) (w) (hw : w ∈ Icc c C)
      (hs' : Secure (packed (a x)) w) : z x = w :=
    (hs x hx).unique hs' (hne x hx) (hp x hx) (hc.trans_le hw.1)
  have hzcont : ContinuousOn z tile := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    obtain ⟨u, hu₁, hu₂⟩ := continuousOn_iff_isClosed.mp hcont _
      (closed_has_secure ((isCompact_Icc (a := c) (b := C)).inter_right ht))
    refine ⟨u, hu₁, ?_⟩
    rw [← hu₂]
    ext x
    constructor
    · rintro ⟨ht', hx⟩
      exact ⟨⟨_, ⟨hz x hx, ht'⟩, hs x hx⟩, hx⟩
    · rintro ⟨⟨w, ⟨hw, ht'⟩, hs'⟩, hx⟩
      exact ⟨show z x ∈ t by rw [hu x hx w hw hs']; exact ht', hx⟩
  have hg : Gate z :=
    Gate.packed_root ha hzcont fun x hx =>
      ⟨(hs x hx).1, (hs x hx).ne (hne x hx) ⟨hp x hx, by linarith [hp x hx]⟩⟩
  exact (Ready.unit hg (fun x hx => (hp x hx).ne')).congr fun x hx =>
    hu x (box_tile hx) _ (hy x hx).1 (hy x hx).2

/-! ## Normalizing by a dominant coefficient -/

open Asymptotics

structure Clear (d : ℕ) (P : BoxSpace n → ℝ[X]) : Prop where
  degree (x) : x ∈ box → (P x).natDegree ≤ d
  ready (i : Fin (d+1)) : Ready (fun x => (P x).coeff i)
  compare (i j : Fin (d+1)) : Compare (fun x => (P x).coeff i) (fun x => (P x).coeff j)

namespace Clear
variable {P : BoxSpace n → ℝ[X]}

lemma normalize (h : Clear d P) (hne : ¬ ∀ x ∈ box, P x = 0) :
    ∃ (f : BoxSpace n → ℝ) (a : BoxSpace n → (Fin (d+1) → ℝ)),
      Ready f ∧ (∀ i, Gate (fun x => a x i)) ∧ (∀ x ∈ tile, packed (a x) ≠ 0) ∧
      ∀ x ∈ box, f x ≠ 0 ∧ packed (a x) = C (f x)⁻¹ * P x := by
  obtain ⟨j, hj⟩ := max_compare _ h.compare
  have hn : ∀ x ∈ box, (P x).coeff j ≠ 0 := by
    refine (h.ready j).ne_or_zero.resolve_right ?_
    intro hz
    apply hne
    intro x hx
    have he (i : Fin (d+1)) : (P x).coeff i = 0 := by
      obtain ⟨_, hb⟩ := box_O.mp (hj i)
      simpa [hz x hx] using hb x hx
    rw [← packed_eq (h.degree _ hx)]
    simp [packed, he]
  have hg (i : Fin (d+1)) : ∃ g, Gate g ∧
      EqOn (fun x => (P x).coeff i / (P x).coeff j) g box := by
    obtain ⟨B, hb⟩ := box_O.mp (hj i)
    refine ((h.ready i).div (h.ready j)).gate (C := B) (fun x hx => ?_)
    simp only [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (hn x hx))).mpr (hb x hx)
  choose g hg he using hg
  refine ⟨_, (fun x i => g i x), h.ready j, hg, ?_, ?_⟩
  · have hu : ∀ x ∈ tile, g j x = 1 :=
      from_box (p := (· = 1)) (hg j).cont isClosed_singleton fun x hx =>
        (he j hx).symm.trans (div_self (hn x hx))
    intro x hx hz
    have := packed_coeff (fun i => g i x) j
    simp [hz, hu x hx] at this
  · intro x hx
    refine ⟨hn x hx, ?_⟩
    dsimp only
    conv_rhs => rhs; rw [← packed_eq (h.degree _ hx)]
    simp only [packed, ← he _ hx, div_eq_inv_mul, map_mul, Finset.mul_sum, mul_assoc]

lemma eval (h : Clear d P) (hp : ∀ x ∈ box, Firm (P x) 2) :
    Ready (fun x => (P x).eval 1) := by
  by_cases hz : ∀ x ∈ box, P x = 0
  · left; intro x hx; simp [hz x hx]
  obtain ⟨f, a, hf, ha, hn, he⟩ := h.normalize hz
  have firm : ∀ x ∈ tile, Firm (packed (a x)) 2 := by
    apply from_box (p := fun v => Firm (packed v) 2)
      (continuousOn_pi.mpr fun i => (ha i).cont)
      (closed_firm (fun y => continuous_eval_packed continuous_id continuous_const)
        continuous_const)
    intro x hx
    rw [(he x hx).2]
    exact (hp x hx).C_mul _
  refine (hf.mul (Ready.unit (Gate.packed_one ha)
    (fun x hx => (firm x hx).ne (hn x hx) (by norm_num)))).congr ?_
  intro x hx
  simp [(he x hx).2, (he x hx).1]

lemma root (h : Clear d P) (hne : ¬ ∀ x ∈ box, P x = 0)
    {y : BoxSpace n → ℝ} {c C : ℝ} (hc : 0 < c)
    (hy : ∀ x ∈ box, y x ∈ Icc c C ∧ Secure (P x) (y x)) :
    Ready y := by
  obtain ⟨f, a, _, ha, hn, he⟩ := h.normalize hne
  apply ready_packed_secure (C := C) ha hn hc
  intro x hx
  rw [(he x hx).2]
  exact ⟨(hy x hx).1, (hy x hx).2.C_mul _⟩

end Clear

/-! ## How to guarantee firmness -/

end SemialgMoments.K.Rect
