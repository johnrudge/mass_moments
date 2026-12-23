module

public import Problem26.SectorClaims
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The blocks S1–S4, E1, E2 of the construction of the thimble current

Each block is a `Prop`-valued `def`, and all of them are proved:

| block | statement | proof | paper |
|---|---|---|---|
| S1 | `S1Finite` | `s1Finite` (`S1Bridge.lean`, from `Problem26.S1`) | Theorem 8.2 |
| S2 | `S2Push` | `s2Push` (`S2Push.lean`) | Proposition 9.1 |
| S3 | `S3Contract` | `S3.s3Contract` (`S3.lean`) | Proposition 10.1 |
| S4 | `S4Stokes` | `Problem26.S4.s4Stokes` (`Problem26/S4/Bridge.lean`) | Proposition 11.5 |
| E1 | `TameMass` | `tameMass` (`E1.lean`) | Lemma 6.3 |
| E2 | `SACalculus` | `sACalculus` (`E2.lean`) | compare Section 2.2 |

Block S5 (`Assembly.lean`) deduces `ThimbleCurrent n` from them (paper, Theorem 12.1).

The thimble is one map `P : Q × [0,2) → ℂ^n` (here `Q × [0,2)` is the subset
`{u : ℝ^{n+1} | 0 ≤ u 0 < 2, (u 1, …, u n) ∈ Q}` of `ℝ^{n+1}`, coordinate `0` = time): on `[0,1]`
the straight homotopy from `Q` to `Ψ(Q)` (S2), on `[1,2)` the cut-off contraction `G` (S3).
`F = f ∘ P` and `g = -det ∂(conj F, P_1, …, P_n)/∂(t, x)` on `Q × [0,2)`.

Order of choices: cone (from S1) → triangulation and `δ` (S3) → push (S2, for that `δ`) →
contraction (S3). It is not circular: `S3Contract` is applied first and returns `δ`, and `S2Push`
holds for every `δ > 0`.

All blocks which involve a polynomial are stated for `ℚ̄` coefficients.
-/

open MeasureTheory MvPolynomial Filter Topology Set
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace Problem26.Thimble

variable {n : ℕ}

/-! ## Basic objects -/

/-- Polynomial evaluation `f(z)`, `z ∈ ℂ^n`. -/
def ev (f : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : ℂ := MvPolynomial.eval z f

/-- The cube `Q = [0,1]^n`. -/
def cube (n : ℕ) : Set (Fin n → ℝ) := Set.Icc 0 1

/-- The real embedding `ℝ^n → ℂ^n`. -/
def emb (x : Fin n → ℝ) : Fin n → ℂ := fun j => (x j : ℂ)

/-- The weight `m(w) = min(|w|, |1 - w|)` (`ϱ` in the paper, (8.1)). -/
def weight (w : ℂ) : ℝ := min ‖w‖ ‖1 - w‖

/-- `D(z) = (Σ_j m(z_j)² |∂_j f(z)|²)^{1/2}` (paper, (8.1)). Written as
`√(Σ_j (m(z_j) |∂_j f(z)|)²)`, so that `Dfun f` is definitionally `Problem26.S1.Dfun (∂_j f)` of
`Problem26/S1/Chart.lean` (with `weight = Problem26.S1.mw`), and `KD f` is definitionally
`Problem26.S1.KDpoly f`; `S1Finite n` is then `Problem26.S1.kd_finite_poly`
(`Problem26/S1/Poly.lean`; its hypothesis `∀ d, IsAlgebraic ℚ (f.coeff d)` is `QbarCoeffs f` via
`mem_algebraicClosure_iff`). -/
def Dfun (f : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : ℝ :=
  √(∑ j, (weight (z j) * ‖MvPolynomial.eval z (MvPolynomial.pderiv j f)‖) ^ 2)

/-- `K_D = {c ∈ ℂ : ∃ z_k, D(z_k) → 0, f(z_k) → c}` (paper, Definition 8.1). -/
def KD (f : MvPolynomial (Fin n) ℂ) : Set ℂ :=
  {c | ∃ z : ℕ → (Fin n → ℂ), Tendsto (fun k => Dfun f (z k)) atTop (𝓝 0) ∧
    Tendsto (fun k => ev f (z k)) atTop (𝓝 c)}

/-- The open infinite cone `{s ≠ 0 : γ₁ < arg s < γ₂}` (the set `V` of the construction). -/
def openCone (γ₁ γ₂ : ℝ) : Set ℂ := {s | s ≠ 0 ∧ γ₁ < Complex.arg s ∧ Complex.arg s < γ₂}

/-- The closed cone minus the vertex, `{s ≠ 0 : α₁ ≤ arg s ≤ α₂}`. -/
def closedCone (α₁ α₂ : ℝ) : Set ℂ := {s | s ≠ 0 ∧ α₁ ≤ Complex.arg s ∧ Complex.arg s ≤ α₂}

/-- The box `[0,T] × Q ⊆ ℝ^{n+1}` (coordinate `0` is time). -/
def box (n : ℕ) (T : ℝ) : Set (Fin (n + 1) → ℝ) := Set.Icc 0 (Fin.cons T 1)

/-- The Jacobian of the thimble current (paper, (11.12)):
`det ∂(conj (f∘P), P_1, …, P_n) / ∂(u_0, u_1, …, u_n)` (complex entries, through `fderiv`; it is the
density of `P^*(d f̄ ∧ dz_1 ∧ … ∧ dz_n)` w.r.t. `du_0 ∧ … ∧ du_n`). -/
def jac (f : MvPolynomial (Fin n) ℂ) (P : (Fin (n + 1) → ℝ) → (Fin n → ℂ))
    (u : Fin (n + 1) → ℝ) : ℂ :=
  Matrix.det (Matrix.of fun i k : Fin (n + 1) =>
    (Fin.cases (fderiv ℝ (fun w => (starRingEnd ℂ) (ev f (P w))) u)
      (fun j => fderiv ℝ (fun w => P w j) u) i : (Fin (n + 1) → ℝ) →L[ℝ] ℂ) (Pi.single k 1))

/-- The face Jacobian `det ∂(P_1, …, P_n)/∂(x_1, …, x_n)` of the slice `x ↦ P(t, x)` (density of
`P^*(dz_1 ∧ … ∧ dz_n)` on the face `{t} × Q`). -/
def faceDet (P : (Fin (n + 1) → ℝ) → (Fin n → ℂ)) (t : ℝ) (x : Fin n → ℝ) : ℂ :=
  Matrix.det (Matrix.of fun j k : Fin n =>
    fderiv ℝ (fun y : Fin n → ℝ => P (Fin.cons t y) j) x (Pi.single k 1))

/-! ## S1: the finiteness lemma -/

/-- **S1** (paper, Theorem 8.2). For `f` with `ℚ̄` coefficients, `K_D` is finite. (The corollary
used by S2, "compact `A` with `A ∩ K_D = ∅` ⇒ `D ≥ c₀ > 0` on `f⁻¹(A)`", is proved in
`Assembly.lean` as `Problem26.Thimble.lowerBound_of_disjoint`.) Idea of proof: `Rect.complete` on
`ℝ^{2n}` for `Re z_j`, `Im z_j`, `Re z_j - 1`, `D/(1+D)` and the real and imaginary parts of
`f/√(1+|f|²)`; log-derivative bound `|∂_{u_i} z_j| ≤ C m_j`; closure argument on the limiting face.

Proved: `Problem26.Thimble.s1Finite` (`S1Bridge.lean`), from `Problem26.S1.kd_finite_poly`. -/
def S1Finite (n : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin n) ℂ, QbarCoeffs f → (KD f).Finite

/-! ## S2: the push -/

/-- **S2** (paper, Proposition 9.1). Let `α₁ < γ₁ < γ₂ < α₂` be angles in `(-π, π]` and suppose `D`
is bounded below on `f⁻¹(A)` for every compact `A` in the closed cone `{α₁ ≤ arg ≤ α₂} ∖ {0}` (this
is S1's corollary when that cone misses `K_D ∖ {0}`). Then for every `δ > 0` there is a continuous
`SA ∅` map `Ψ : Q → ℂ^n` (the composite of Euler maps `E_h = id + hV`,
`V_j = -χ(f) f m_j² conj(∂_j f) / max(D², c)`, with rational `h` and `c` and a cut-off `χ` with
rational data, supported in the closed cone `[α₁, α₂]`) which
* preserves every face flat: `x_j ∈ {0,1} ⇒ Ψ(x)_j = x_j`,
* pushes the cube off the open cone `(γ₁, γ₂)` above radius `δ`: `f(Ψ x) ∈ cone ⇒ |f(Ψ x)| < δ`.
`Measurable Ψ` is stated explicitly (it follows from `SA ∅` by quantifier elimination). The
straight homotopy `(1-t)x + tΨ(x)` is built in `Assembly.lean`.

Proved: `Problem26.Thimble.s2Push`. -/
def S2Push (n : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin n) ℂ, QbarCoeffs f →
  ∀ α₁ γ₁ γ₂ α₂ : ℝ, -Real.pi < α₁ → α₁ < γ₁ → γ₁ < γ₂ → γ₂ < α₂ → α₂ ≤ Real.pi →
    (∀ A : Set ℂ, IsCompact A → A ⊆ closedCone α₁ α₂ →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z, ev f z ∈ A → c₀ ≤ Dfun f z) →
    ∀ δ : ℝ, 0 < δ →
    ∃ Ψ : (Fin n → ℝ) → (Fin n → ℂ), Geo.SA ∅ Ψ ∧ Measurable Ψ ∧ ContinuousOn Ψ (cube n) ∧
      (∀ x ∈ cube n, ∀ j, (x j = 0 ∨ x j = 1) → Ψ x j = (x j : ℂ)) ∧
      (∀ x ∈ cube n, ev f (Ψ x) ∈ openCone γ₁ γ₂ → ‖ev f (Ψ x)‖ < δ)

/-! ## S3: the contraction to the zero fibre -/

/-- **S3** (paper, Proposition 10.1). For an open cone `V = (γ₁, γ₂)` with algebraic directions
there are `δ > 0` and a continuous `SA ∅` map `G : [0,1) × ℂ^n → ℂ^n` such that
1. `G(0, z) = z`;
2. `G` preserves every flat: `z_j ∈ {0,1} ⇒ G(s, z)_j = z_j`;
3. `G` does not create points over `V`: `f(G(s,z)) ∈ V ⇒ f(z) ∈ V`;
4. uniform convergence to the zero fibre on `{|f| < δ}`: for every `ε > 0` there is `s₀ < 1` with
   `|f(G(s,z))| < ε` for `s ∈ [s₀, 1)`, `|f(z)| < δ`;
5. far-field bound: `|f(G(s,z))| ≤ max(|f(z)|, 1)`.

Construction: `𝒢 = closure{(z/√(1+|z|²), f̃(z))}`, `f̃ = f/√(1+|f|²)`, `Z = {f̃ = 0}`; triangulate
`𝒢` compatibly with `Z`, the finite locus, every flat and `f̃⁻¹(V)`; `H` is a homotopy on an open
neighbourhood `U` of `Z` (`contraction_core` in `S3Core.lean`, after OAI's `Cut.move`), which
preserves open simplices for `s < 1` (gives 2, 3) and converges uniformly (gives 4);
`G(s,z) = H(s·β(z), z)` with a cut-off `β = 1` on `{|f̃| ≤ δ₁}`, `β = 0` on `{|f̃| ≥ 2δ₁}`, where
`δ₁` is rational and so small that `{|f̃| ≤ 2δ₁} ⊆ U` and the `H`-paths from this set stay in
`{|f̃| < 1/2}` (gives 5); `δ = δ₁`. Constant `f` is allowed. `Measurable G` is stated explicitly.

Proved: `Problem26.Thimble.S3.s3Contract`. -/
def S3Contract (n : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin n) ℂ, QbarCoeffs f →
  ∀ γ₁ γ₂ : ℝ, -Real.pi < γ₁ → γ₁ < γ₂ → γ₂ ≤ Real.pi →
    Complex.exp (γ₁ * Complex.I) ∈ KZ.Qbar → Complex.exp (γ₂ * Complex.I) ∈ KZ.Qbar →
    ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℝ × (Fin n → ℂ) → (Fin n → ℂ),
      Geo.SA ∅ G ∧ Measurable G ∧ ContinuousOn G (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ) ∧
      (∀ z, G (0, z) = z) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ z j, (z j = 0 ∨ z j = 1) → G (s, z) j = z j) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ z, ev f (G (s, z)) ∈ openCone γ₁ γ₂ → ev f z ∈ openCone γ₁ γ₂) ∧
      (∀ ε : ℝ, 0 < ε → ∃ s₀ : ℝ, s₀ < 1 ∧
        ∀ s ∈ Set.Ico s₀ 1, ∀ z, ‖ev f z‖ < δ → ‖ev f (G (s, z))‖ < ε) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ z, ‖ev f (G (s, z))‖ ≤ max ‖ev f z‖ 1)

/-! ## S4: Stokes on the box -/

/-- **S4** (Stokes' theorem; paper, Proposition 11.5, where `T` may be any positive real algebraic
number), in the form used by S5.
Let `P : [0,T] × Q → ℂ^n` (`T ∈ ℚ`, `T > 0`) be continuous and `SA ∅`, with the side faces in the
flats: `x_j ∈ {0,1} ⇒ P(t,x)_j = x_j`. Then the current density `jac f P` is integrable on the box,
and for every smooth compactly supported `X : ℂ → ℂ`
`∫_{[0,T]×Q} (∂X/∂s̄)(f(P u)) · jac f P u du
   = ∫_Q X(f(P(T,x))) faceDet P T x dx − ∫_Q X(f(P(0,x))) faceDet P 0 x dx`.
This is Stokes `∫_B P^* dη = ∫_{∂B} P^* η` for `η = X(f(z)) dz_1 ∧ … ∧ dz_n`,
`dη = (∂̄X)(f) d f̄ ∧ dz` (since `df ∧ dz = 0`); the side faces give `0` since `dz_j` restricts to `0`
on `{x_j ∈ {0,1}}`; orientation: product orientation `du_0 ∧ du_1 ∧ … ∧ du_n`, outward normal first.
The face integrands are integrable too (finite mass), so the Bochner integrals are the true ones.

Proved: `Problem26.S4.s4Stokes`. -/
def S4Stokes (n : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin n) ℂ, QbarCoeffs f →
  ∀ (T : ℚ) (P : (Fin (n + 1) → ℝ) → (Fin n → ℂ)), 0 < T → Geo.SA ∅ P →
    ContinuousOn P (box n T) →
    (∀ u ∈ box n T, ∀ j : Fin n, (u j.succ = 0 ∨ u j.succ = 1) → P u j = (u j.succ : ℂ)) →
    IntegrableOn (jac f P) (box n T) ∧
    ∀ X : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) X → HasCompactSupport X →
      ∫ u in box n T, dbar X (ev f (P u)) * jac f P u
        = (∫ x in cube n, X (ev f (P (Fin.cons (T : ℝ) x))) * faceDet P T x)
          - ∫ x in cube n, X (ev f (P (Fin.cons 0 x))) * faceDet P 0 x

/-! ## The auxiliary blocks E1 and E2 -/

/-- **E1 (`TameMass`)** (paper, Lemma 6.3). An `SA ∅` density `g₀` pushed forward by an `SA ∅` map
`F₀`, with `|F₀| ≤ ρ` on `{g₀ ≠ 0}` and finite mass over every `{|F₀| ≥ r}`, `r > 0`, has
`|F₀|^{w₀-1} |g₀|` integrable for some `w₀ > 0`. Idea of proof: in a `Rect` chart `|F₀∘τ| ~ u^a`,
`|g₀∘τ · Jτ| ~ u^b`; finite mass over `{|F₀| ≥ r}` forces `b_j > -1` whenever `a_j = 0`, so every
chart integral converges for large `w₀`. (Equivalently: `r ↦ ∫_{|F₀| ≥ r} |g₀|` is a constructible
function, hence `O(r^{-A})`.)

Proved: `Problem26.Thimble.tameMass`. -/
def TameMass : Prop :=
  ∀ (N : ℕ) (F₀ g₀ : (Fin N → ℝ) → ℂ) (ρ : ℝ), Geo.SA ∅ F₀ → Geo.SA ∅ g₀ →
    Measurable F₀ → Measurable g₀ → (∀ u, g₀ u ≠ 0 → ‖F₀ u‖ ≤ ρ) →
    (∀ r : ℝ, 0 < r → IntegrableOn g₀ {u | r ≤ ‖F₀ u‖}) →
    ∃ w₀ : ℝ, 0 < w₀ ∧ Integrable (fun u => ‖F₀ u‖ ^ (w₀ - 1) * ‖g₀ u‖)

/-- **E2 (`SACalculus`)**: the semialgebraic calculus facts used by the assembly. For `f` with `ℚ̄`
coefficients and `SA ∅` `P : ℝ^{n+1} → ℂ^n`: `f ∘ P` and the Jacobian `jac f P` are `SA ∅`
(derivatives of `SA ∅` maps are `SA ∅`: `sa_partials'` in `E2.lean`; algebraic constants: OAI
`Geo/SA/Points.lean`, `complex_alg`); and a sector `sector 1 θ₁ θ₂` with algebraic directions is an
`SA ∅` set.

Proved: `Problem26.Thimble.sACalculus`. -/
def SACalculus (n : ℕ) : Prop :=
  (∀ f : MvPolynomial (Fin n) ℂ, QbarCoeffs f → ∀ P : (Fin (n + 1) → ℝ) → (Fin n → ℂ),
    Geo.SA ∅ P → Geo.SA ∅ (fun u => ev f (P u)) ∧ Geo.SA ∅ (jac f P)) ∧
  (∀ θ₁ θ₂ : ℝ, -Real.pi < θ₁ → θ₁ < θ₂ → θ₂ ≤ Real.pi →
    Complex.exp (θ₁ * Complex.I) ∈ KZ.Qbar → Complex.exp (θ₂ * Complex.I) ∈ KZ.Qbar →
    Geo.SA ∅ (fun s : ℂ => s ∈ sector 1 θ₁ θ₂))

end Problem26.Thimble

end
