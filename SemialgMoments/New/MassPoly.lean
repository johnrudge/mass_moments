module

public import SemialgMoments.LimsupAlg
public import SemialgMoments.Inhom
public import SemialgMoments.PolytopeQbar
public import SemialgMoments.Disc
public import SemialgMoments.R.Pair
public import SemialgMoments.New.ConseqBase
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Parts of the statements of paper on polynomials which are not in `Main.lean`

* `poly_limsup_algebraic`: algebraicity of the upper limit in Theorem 1.9 (iii).
* `polytope_limsup_pos`, `polytope_limsup_algebraic`: the displayed statement after the proof of
  Corollary 1.10.
* `inhom_limsup_algebraic`: algebraicity of the upper limit in Theorem 1.13.
* `tendsto_factorial_one`: the limit at the end of the proof of Theorem 1.13, for `a = 1`.
-/

open MeasureTheory Set Filter Topology Problem26
open OAI.NumberTheory.Transcendence
open scoped Nat

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- **Theorem 1.9 (iii), second part.** -/
theorem poly_limsup_algebraic {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)
    (hf : ∀ i s, AddMonoidAlgebra.coeff (f i) s ∈ KZ.Qbar)
    (hh : ∀ i s, AddMonoidAlgebra.coeff (h i) s ∈ KZ.Qbar) :
    IsAlgebraic ℚ (limsupRoot (polyMoment f h)) := by
  have h1 := theorem_growth_algebraic (polyPair f h hf hh)
  rwa [show (polyPair f h hf hh).moment = polyMoment f h from funext (polyPair_moment f h hf hh)] at h1

/-! ## Polytopes -/

/-- **The displayed statement after the proof of Corollary 1.10**, positivity. -/
theorem polytope_limsup_pos {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsPolytopeUnion A)
    (f h : MvPolynomial (Fin n) ℂ) (hf : f ≠ 0) (hne : ∃ m : ℕ, ∫ x in A, evR f x ^ m * evR h x ≠ 0) :
    0 < limsupRoot fun m => ∫ x in A, evR f x ^ m * evR h x := by
  obtain ⟨-, k, V, -, hA⟩ := hA
  obtain ⟨r, ψ, J, hinj, hint⟩ := polytope_pullback V hA
  have h1 : (fun m => ∫ x in A, evR f x ^ m * evR h x) =
      polyMoment (n := fun _ : Fin r => n) (fun i => pull (ψ i) f) (fun i => pull (ψ i) h * J i) :=
    funext fun m => hint f h m
  rw [h1]
  refine theorem_poly_ii (fun f h => poly_growth f h) _ _
    (fun i => (map_ne_zero_iff _ (hinj i)).2 hf) ?_
  obtain ⟨m, hm⟩ := hne
  exact ⟨m, by rwa [← hint]⟩

theorem IsAlgPolytopeUnion.sa {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsAlgPolytopeUnion A) :
    Geo.SA ∅ (fun x => x ∈ A) := by
  classical
  obtain ⟨-, k, V, hV, -, rfl⟩ := hA
  choose T hT using fun i => convexHull_eq_ineqsF (F := KZ.RealAlg) (V i) fun v hv j =>
    ⟨⟨v j, mem_algebraicClosure_iff.2 (hV i v hv j)⟩, rfl⟩
  have h1 : (fun x => x ∈ ⋃ i, convexHull ℝ (V i : Set (Fin n → ℝ))) =
      fun x => ∃ i : Fin k, ∀ g ∈ T i, 0 ≤ affF g x := by
    funext x; simp only [mem_iUnion, hT, mem_ofPred_eq]
  rw [h1]
  have hc : ∀ c : KZ.RealAlg, Geo.SA.Const ∅ (algebraMap KZ.RealAlg ℝ c) := fun c =>
    Geo.SA.real_alg (mem_algebraicClosure_iff.1 c.2)
  have h2 : ∀ g : KZ.RealAlg × (Fin n → KZ.RealAlg), Geo.SA ∅ (fun x : Fin n → ℝ => affF g x) := by
    intro g
    simp only [affF_apply]
    sadef
  sadef

/-- The semialgebraic pair `(f, h 1_A)` for polynomials over `ℚ̄` and a union `A` of polytopes with
algebraic vertices. -/
theorem exists_polytope_pair {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsAlgPolytopeUnion A)
    (f h : MvPolynomial (Fin n) ℂ) (hf : ∀ s, AddMonoidAlgebra.coeff f s ∈ KZ.Qbar)
    (hh : ∀ s, AddMonoidAlgebra.coeff h s ∈ KZ.Qbar) :
    ∃ P : SemialgPair, ∀ m, P.moment m = ∫ x in A, evR f x ^ m * evR h x := by
  classical
  have hAs := hA.sa
  have hc : IsCompact A := hA.isPolytopeUnion.isCompact
  have hAm := hc.measurableSet
  have hi : ∀ m : ℕ, (fun x => evR f x ^ m * A.indicator (evR h) x) =
      A.indicator fun x => evR f x ^ m * evR h x := fun m => by
    ext x; by_cases hx : x ∈ A <;> simp [hx]
  refine ⟨{ r := 1
            N := fun _ => n
            f := fun _ => evR f
            g := fun _ => A.indicator (evR h)
            semialg_f := fun _ => semialgFun_iff.2 (sa_evR hf)
            semialg_g := fun _ => semialgFun_iff.2 (by
              have h1 := sa_evR hh
              have h2 : A.indicator (evR h) = fun x => if x ∈ A then evR h x else 0 := by
                ext x; simp [indicator]
              rw [h2]; sadef)
            integrable := fun _ m => by
              rw [hi, integrable_indicator_iff hAm]
              exact (((continuous_evR f).pow m).mul (continuous_evR h)).continuousOn.integrableOn_compact
                hc }, fun m => ?_⟩
  simp only [SemialgPair.moment, Finset.univ_unique, Finset.sum_singleton]
  rw [hi, integral_indicator hAm]

/-- **The displayed statement after the proof of Corollary 1.10**, algebraicity. -/
theorem polytope_limsup_algebraic {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsAlgPolytopeUnion A)
    (f h : MvPolynomial (Fin n) ℂ) (hf : ∀ s, AddMonoidAlgebra.coeff f s ∈ KZ.Qbar)
    (hh : ∀ s, AddMonoidAlgebra.coeff h s ∈ KZ.Qbar) :
    IsAlgebraic ℚ (limsupRoot fun m => ∫ x in A, evR f x ^ m * evR h x) := by
  obtain ⟨P, hP⟩ := exists_polytope_pair hA f h hf hh
  rw [← funext hP]
  exact theorem_growth_algebraic P

/-! ## Theorem 1.13: algebraicity of the upper limit -/

/-- A factor which grows linearly does not change the upper limit. -/
theorem limsupRoot_linear_mul {u : ℕ → ℂ} {C R : ℝ} (hR : 0 ≤ R) (hu : ∀ m, ‖u m‖ ≤ C * R ^ m)
    (d a : ℕ) (ha : 1 ≤ a) :
    limsupRoot (fun m => ((d * m + a : ℕ) : ℂ) * u m) = limsupRoot u := by
  have hgr : ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ((d * m + a : ℕ) : ℝ) ≤ (d / δ + a) * (1 + δ) ^ m := by
    intro δ hδ m
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ δ by linarith) m
    have h2 : (1 : ℝ) ≤ (1 + δ) ^ m := one_le_pow₀ (by linarith)
    have h3 : (m : ℝ) * δ ≤ (1 + δ) ^ m := by linarith
    have h4 : (d : ℝ) * m = d / δ * (m * δ) := by field_simp
    push_cast
    rw [add_mul, h4]
    gcongr
    exact le_mul_of_one_le_right (by positivity) h2
  have hv : ∀ m, ‖((d * m + a : ℕ) : ℂ) * u m‖ ≤ ((d / 1 + a) * C) * ((1 + 1) * R) ^ m := by
    intro m
    rw [norm_mul, Complex.norm_natCast, mul_pow]
    calc _ ≤ ((d / 1 + a) * (1 + 1) ^ m) * (C * R ^ m) :=
          mul_le_mul (hgr 1 one_pos m) (hu m) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
    have h0 := limsupRoot_nonneg hu hR
    obtain ⟨t, ht1, ht2⟩ := exists_between hs
    have ht0 : 0 < t := h0.trans_lt ht1
    obtain ⟨C', hC', h1⟩ := bound_of_limsupRoot_lt hu hR ht1
    have hδ : 0 < s / t - 1 := by rw [sub_pos, one_lt_div ht0]; exact ht2
    refine limsupRoot_le (C := (d / (s / t - 1) + a) * C') (ht0.trans ht2).le fun m => ?_
    rw [norm_mul, Complex.norm_natCast]
    calc _ ≤ ((d / (s / t - 1) + a) * (1 + (s / t - 1)) ^ m) * (C' * t ^ m) :=
          mul_le_mul (hgr _ hδ m) (h1 m) (norm_nonneg _) (by positivity)
      _ = _ := by
          rw [add_sub_cancel, div_pow]; field_simp
  · refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
    have hs0 : 0 < s := (limsupRoot_nonneg hv (by positivity)).trans_lt hs
    obtain ⟨C', -, h⟩ := bound_of_limsupRoot_lt hv (by positivity) hs
    refine limsupRoot_le (C := C') hs0.le fun m => le_trans ?_ (h m)
    rw [norm_mul, Complex.norm_natCast]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    exact_mod_cast (by omega : 1 ≤ d * m + a)

/-- The polynomials with algebraic coefficients. -/
def qbarPoly (τ : Type*) : Subring (MvPolynomial τ ℂ) :=
  (MvPolynomial.map (σ := τ) (algebraMap KZ.Qbar ℂ)).range

theorem coeff_mem_of_qbarPoly {τ : Type*} {p : MvPolynomial τ ℂ} (hp : p ∈ qbarPoly τ)
    (s : τ →₀ ℕ) : AddMonoidAlgebra.coeff p s ∈ KZ.Qbar := by
  obtain ⟨q, rfl⟩ := hp
  rw [MvPolynomial.coeff_map]
  exact (AddMonoidAlgebra.coeff q s).2

theorem C_mem_qbarPoly {τ : Type*} {c : ℂ} (hc : c ∈ KZ.Qbar) : MvPolynomial.C c ∈ qbarPoly τ :=
  ⟨MvPolynomial.C ⟨c, hc⟩, by rw [MvPolynomial.map_C]; rfl⟩

theorem X_mem_qbarPoly {τ : Type*} (i : τ) : (MvPolynomial.X i : MvPolynomial τ ℂ) ∈ qbarPoly τ :=
  ⟨MvPolynomial.X i, MvPolynomial.map_X _ _⟩

theorem aeval_mem_qbarPoly {τ ρ : Type*} {p : MvPolynomial τ ℂ}
    (hp : ∀ s, AddMonoidAlgebra.coeff p s ∈ KZ.Qbar) {T : τ → MvPolynomial ρ ℂ}
    (hT : ∀ i, T i ∈ qbarPoly ρ) : MvPolynomial.aeval T p ∈ qbarPoly ρ := by
  rw [congrArg (MvPolynomial.aeval T) p.as_sum, map_sum]
  refine sum_mem fun s _ => ?_
  rw [MvPolynomial.aeval_monomial]
  exact mul_mem (C_mem_qbarPoly (hp s)) (prod_mem fun i _ => pow_mem (hT i) _)

theorem rename_mem_qbarPoly {τ ρ : Type*} {p : MvPolynomial τ ℂ}
    (hp : ∀ s, AddMonoidAlgebra.coeff p s ∈ KZ.Qbar) (e : τ → ρ) :
    MvPolynomial.rename e p ∈ qbarPoly ρ := by
  rw [MvPolynomial.rename_eq_aeval]
  exact aeval_mem_qbarPoly hp fun i => X_mem_qbarPoly _

theorem stickR_mem {k : ℕ} {n : Fin k → ℕ} (i : Σ b, Fin (n b)) :
    stickR (n := n) i ∈ qbarPoly _ :=
  prod_mem fun _ _ => sub_mem (one_mem _) (X_mem_qbarPoly _)

/-- `exists_polyMoment` with algebraic coefficients. -/
theorem exists_polyMoment_qbar {a d : ℕ} (ha : 1 ≤ a) {p : MvPolynomial (Fin a) ℂ}
    (hp : p.IsHomogeneous d) (hpQ : ∀ s, AddMonoidAlgebra.coeff p s ∈ KZ.Qbar) :
    ∃ (N : ℕ) (F H : MvPolynomial (Fin N) ℂ), (∀ s, AddMonoidAlgebra.coeff F s ∈ KZ.Qbar) ∧
      (∀ s, AddMonoidAlgebra.coeff H s ∈ KZ.Qbar) ∧ ∀ m,
      factorialL _ (p ^ m) / ((d * m + a - 1)! : ℂ) =
        (d * m + a : ℕ) * polyMoment (r := 1) (n := fun _ => N) (fun _ => F) (fun _ => H) m := by
  let E := Fintype.equivFin (Σ _ : Fin 1, Fin a)
  let p' := MvPolynomial.rename (oneBlock a) p
  refine ⟨_, MvPolynomial.rename E (stick p'), MvPolynomial.rename E stickJ, ?_, ?_, fun m => ?_⟩
  · refine coeff_mem_of_qbarPoly (rename_mem_qbarPoly (coeff_mem_of_qbarPoly
      (aeval_mem_qbarPoly (coeff_mem_of_qbarPoly (rename_mem_qbarPoly hpQ _)) fun i => ?_)) _)
    exact mul_mem (X_mem_qbarPoly _) (stickR_mem i)
  · exact coeff_mem_of_qbarPoly (rename_mem_qbarPoly (coeff_mem_of_qbarPoly
      (prod_mem fun i _ => stickR_mem i)) _)
  · have h1 : polyMoment (r := 1) (n := fun _ => _) (fun _ => MvPolynomial.rename E (stick p'))
        (fun _ => MvPolynomial.rename E stickJ) m = cubeInt (stick (p' ^ m) * stickJ) := by
      rw [← cubeInt_rename E, polyMoment, Finset.univ_unique, Finset.sum_singleton]
      congr 1
      ext x
      simp only [evR, map_mul, map_pow]
    have h2 := factorialL_eq ((isBlockHomogeneous_oneBlock hp).pow m)
    rw [← map_pow, factorialL_rename, Fintype.prod_unique,
      map_pow (MvPolynomial.rename (oneBlock a))] at h2
    rw [h1, h2]
    have h3 : (m • fun _ : Fin 1 => d) default + a = (d * m + a - 1) + 1 := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_comm]; omega
    have h4 : d * m + a - 1 + 1 = d * m + a := by omega
    have h5 : ((d * m + a - 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [h3, Nat.factorial_succ, h4, Nat.cast_mul]
    field_simp
    rfl

/-- For `p` homogeneous with algebraic coefficients the upper limit of `|L(p^m)/(dm+a-1)!|^{1/m}` is
algebraic. -/
theorem homog_limsup_algebraic {a d : ℕ} (ha : 1 ≤ a) {p : MvPolynomial (Fin a) ℂ}
    (hp : p.IsHomogeneous d) (hpQ : ∀ s, AddMonoidAlgebra.coeff p s ∈ KZ.Qbar) :
    IsAlgebraic ℚ (limsupRoot fun m => factorialL _ (p ^ m) / ((d * m + a - 1)! : ℂ)) := by
  obtain ⟨N, F, H, hF, hH, h⟩ := exists_polyMoment_qbar ha hp hpQ
  obtain ⟨C, r, -, hr, hb⟩ := polyMoment_bound (r := 1) (n := fun _ => N) (fun _ => F) (fun _ => H)
  rw [funext h, limsupRoot_linear_mul hr hb d a ha]
  exact poly_limsup_algebraic _ _ (fun _ => hF) fun _ => hH

/-- **Theorem 1.13**: the upper limit is algebraic if the coefficients of `p` are algebraic (those of
`R` need not be). -/
theorem inhom_limsup_algebraic {a b d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (p : MvPolynomial (Fin a) ℂ)
    (hp : p.IsHomogeneous d) (hp0 : p ≠ 0) (hpQ : ∀ s, AddMonoidAlgebra.coeff p s ∈ KZ.Qbar)
    (R : MvPolynomial (Option (Fin b)) ℂ) (hR : R.totalDegree < d) :
    IsAlgebraic ℚ (limsupRoot fun m =>
      factorialL _ (inhomPoly p R ^ m) / ((d * m + a - 1)! : ℂ)) := by
  rw [(theorem_inhom (fun f h => poly_growth f h) ha hd p hp hp0 R hR).1]
  exact homog_limsup_algebraic ha hp hpQ

/-! ## The case `a = 1` -/

/-- **paper, end of the proof of Theorem 1.13.** Let `f = c x^d + R(x, y₁,…,y_b)` with `c ≠ 0`,
`d ≥ 1` and `deg R < d`, and let `r` be the coefficient of `x^{d-1}` in `R`. Then
`L(f^m)/(c^m (dm)!) → e^{r/(dc)}`. (The variable `x` of `R` is `none`.) -/
theorem tendsto_factorial_one {b d : ℕ} (hd : 1 ≤ d) {c : ℂ} (hc : c ≠ 0)
    (R : MvPolynomial (Option (Fin b)) ℂ) (hR : R.totalDegree < d) :
    Tendsto (fun m : ℕ => factorialL _ (inhomPoly (MvPolynomial.C c * MvPolynomial.X (0 : Fin 1) ^ d)
      R ^ m) / (c ^ m * ((d * m)! : ℂ))) atTop
      (𝓝 (Complex.exp (AddMonoidAlgebra.coeff R (Finsupp.single none (d - 1)) / (d * c)))) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hR' : R.totalDegree ≤ e := by omega
  set p : MvPolynomial (Fin 1) ℂ := MvPolynomial.C c * MvPolynomial.X 0 ^ (e + 1) with hp
  have hph : p.IsHomogeneous (e + 1) := by
    have := (MvPolynomial.isHomogeneous_C (Fin 1) c).mul
      (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (0 : Fin 1) (e + 1))
    simpa using this
  have hpow : ∀ j : ℕ, factorialL _ (p ^ j) = c ^ j * (((e + 1) * j)! : ℂ) := by
    intro j
    rw [hp, mul_pow, ← map_pow, ← pow_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, factorialL_monomial]
    simp
  let θ := inhomθ 1 (e + 1) R
  have hB : ∀ m, factorialL _ (inhomPoly p R ^ m) / (c ^ m * (((e + 1) * m)! : ℂ)) =
      ∑' K, θ m K / c ^ K := by
    intro m
    have h1 := inhom_expansion le_rfl hph R m
    simp only [Nat.add_sub_cancel] at h1
    rw [mul_comm (c ^ m), ← div_div, h1, Finset.sum_div,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, tsum_eq_sum (s := Finset.range m.succ)]
    · refine Finset.sum_congr rfl fun K hK => ?_
      have hK' : K ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hK)
      have h2 : (((e + 1) * (m - K))! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have h3 : c ^ m = c ^ (m - K) * c ^ K := by rw [← pow_add, Nat.sub_add_cancel hK']
      simp only [hpow, h3, θ]
      field_simp
    · intro K hK
      have : ¬ K ≤ m := fun h => hK (Finset.mem_range.2 (Nat.lt_succ_of_le h))
      simp only [θ, inhomθ, if_neg this, zero_div]
  simp_rw [hB]
  have hlim : Complex.exp (AddMonoidAlgebra.coeff R (Finsupp.single none (e + 1 - 1)) /
      (((e + 1 : ℕ) : ℂ) * c)) = ∑' K : ℕ, (AddMonoidAlgebra.coeff R (Finsupp.single none e) /
        ((e + 1 : ℕ) : ℂ)) ^ K / K ! / c ^ K := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, Nat.add_sub_cancel]
    refine tsum_congr fun K => ?_
    rw [← div_div, div_pow _ c]
    ring
  rw [hlim]
  refine tendsto_tsum_of_dominated_convergence (bound := fun K : ℕ => (l1 R / ‖c‖) ^ K / K !)
    (Real.summable_pow_div_factorial _) (fun K => ?_) (Eventually.of_forall fun m K => ?_)
  · exact (tendsto_inhomθ le_rfl hR' K).div_const _
  · rw [norm_div, norm_pow, div_pow, div_right_comm]
    gcongr
    exact inhomθ_le le_rfl hR' m K

/-- For `a = 1`, `L(f^m) ≠ 0` for all sufficiently large `m`. -/
theorem eventually_factorial_one_ne_zero {b d : ℕ} (hd : 1 ≤ d) {c : ℂ} (hc : c ≠ 0)
    (R : MvPolynomial (Option (Fin b)) ℂ) (hR : R.totalDegree < d) :
    ∀ᶠ m : ℕ in atTop, factorialL _ (inhomPoly (MvPolynomial.C c * MvPolynomial.X (0 : Fin 1) ^ d)
      R ^ m) ≠ 0 := by
  filter_upwards [(tendsto_factorial_one hd hc R hR).eventually_ne (Complex.exp_ne_zero _)] with m hm h
  exact hm (by rw [h, zero_div])

end SemialgMoments

end
