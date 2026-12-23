module

public import SemialgMoments.R.Bridge
public import SemialgMoments.R.SumFam
public import SemialgMoments.R.GrowthReal
public import SemialgMoments.PairThms
public import SemialgMoments.PolyDefs

/-!
# The growth theorem over `ℝ` (paper, Theorem 1.8)

* `SemialgSetR A`, `SemialgFunR f`, `SemialgPairR`: semialgebraic sets, functions and pairs with
  real coefficients (trusted definitions, Mathlib only; they follow `SemialgMoments.Defs`).
* `theorem_growth_real`: `limsup |M_m|^{1/m} = 0` iff `M_m = 0` for all large `m`.
* `poly_growth`: the case of polynomials on cubes.
-/

open MeasureTheory Metric Set Filter Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ## Definitions -/

/-- A sign condition: `P(x) > 0` for `(P, true)`, `P(x) ≤ 0` for `(P, false)`. -/
def SignCondR {n : ℕ} (x : Fin n → ℝ) (t : MvPolynomial (Fin n) ℝ × Bool) : Prop :=
  if t.2 then 0 < MvPolynomial.eval x t.1 else MvPolynomial.eval x t.1 ≤ 0

/-- `A ⊆ ℝⁿ` is semialgebraic (over `ℝ`): a finite union of finite intersections of sets
`{P > 0}`, `{P ≤ 0}`, where the `P` are polynomials with real coefficients. -/
def SemialgSetR {n : ℕ} (A : Set (Fin n → ℝ)) : Prop :=
  ∃ region : List (List (MvPolynomial (Fin n) ℝ × Bool)),
    A = ⋃ clause ∈ region, {x | ∀ t ∈ clause, SignCondR x t}

/-- `f : ℝⁿ → ℂ` is semialgebraic (over `ℝ`): its graph `{(x, Re f(x), Im f(x))}` is. -/
def SemialgFunR {n : ℕ} (f : (Fin n → ℝ) → ℂ) : Prop :=
  SemialgSetR {y : Fin (n + 2) → ℝ |
    y (Fin.natAdd n 0) = (f fun i => y (Fin.castAdd 2 i)).re ∧
    y (Fin.natAdd n 1) = (f fun i => y (Fin.castAdd 2 i)).im}

/-- A semialgebraic pair over `ℝ` (paper, Definition 1.1). `ℝ⁰` is a point of mass `1`. -/
structure SemialgPairR where
  /-- number of terms -/
  r : ℕ
  /-- dimensions -/
  N : Fin r → ℕ
  /-- the functions `f_i` -/
  f : ∀ i, (Fin (N i) → ℝ) → ℂ
  /-- the densities `g_i` -/
  g : ∀ i, (Fin (N i) → ℝ) → ℂ
  semialg_f : ∀ i, SemialgFunR (f i)
  semialg_g : ∀ i, SemialgFunR (g i)
  integrable : ∀ i (m : ℕ), Integrable (fun x => f i x ^ m * g i x)

namespace SemialgPairR

/-- `M_m = Σ_i ∫ f_i^m g_i`. -/
def moment (P : SemialgPairR) (m : ℕ) : ℂ := ∑ i, ∫ x, P.f i x ^ m * P.g i x

/-- `μ({f ∈ B})`, the value distribution. -/
def mass (P : SemialgPairR) (B : Set ℂ) : ℂ := ∑ i, ∫ x in P.f i ⁻¹' B, P.g i x

end SemialgPairR

/-! ## The bridge to the definability calculus -/

namespace SemialgSetR

variable {n : ℕ} {A B : Set (Fin n → ℝ)}

theorem empty : SemialgSetR (∅ : Set (Fin n → ℝ)) := ⟨[], by simp⟩

theorem univ : SemialgSetR (Set.univ : Set (Fin n → ℝ)) := ⟨[[]], by simp⟩

theorem union (hA : SemialgSetR A) (hB : SemialgSetR B) : SemialgSetR (A ∪ B) := by
  obtain ⟨R, rfl⟩ := hA
  obtain ⟨S, rfl⟩ := hB
  refine ⟨R ++ S, ?_⟩
  ext x
  simp only [mem_union, mem_iUnion, List.mem_append, exists_prop, mem_ofPred_eq]
  constructor
  · rintro (⟨c, h, h'⟩ | ⟨c, h, h'⟩)
    exacts [⟨c, .inl h, h'⟩, ⟨c, .inr h, h'⟩]
  · rintro ⟨c, h | h, h'⟩
    exacts [.inl ⟨c, h, h'⟩, .inr ⟨c, h, h'⟩]

theorem inter (hA : SemialgSetR A) (hB : SemialgSetR B) : SemialgSetR (A ∩ B) := by
  obtain ⟨R, rfl⟩ := hA
  obtain ⟨S, rfl⟩ := hB
  refine ⟨R.flatMap fun c => S.map fun d => c ++ d, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion, List.mem_flatMap, List.mem_map, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨c, h, h'⟩, ⟨d, k, k'⟩⟩
    exact ⟨_, ⟨c, h, d, k, rfl⟩, fun t ht => (List.mem_append.1 ht).elim (h' t) (k' t)⟩
  · rintro ⟨_, ⟨c, h, d, k, rfl⟩, h'⟩
    exact ⟨⟨c, h, fun t ht => h' t (List.mem_append_left _ ht)⟩,
      ⟨d, k, fun t ht => h' t (List.mem_append_right _ ht)⟩⟩

theorem sign (t : MvPolynomial (Fin n) ℝ × Bool) : SemialgSetR {x | SignCondR x t} :=
  ⟨[[t]], by
    ext x
    simp only [List.mem_singleton, iUnion_iUnion_eq_left, forall_eq]⟩

theorem compl (hA : SemialgSetR A) : SemialgSetR Aᶜ := by
  obtain ⟨R, rfl⟩ := hA
  have hc : ∀ c : List (MvPolynomial (Fin n) ℝ × Bool),
      SemialgSetR {x | ∀ t ∈ c, SignCondR x t}ᶜ := by
    intro c
    induction c with
    | nil => simpa using empty (n := n)
    | cons t c ih =>
      convert (sign (t.1, !t.2)).union ih using 1
      ext x
      have : SignCondR x (t.1, !t.2) ↔ ¬ SignCondR x t := by
        rcases t with ⟨p, _ | _⟩ <;> simp [SignCondR]
      simp only [mem_compl_iff, mem_ofPred_eq, List.forall_mem_cons, mem_union, this]
      tauto
  induction R with
  | nil => simpa using univ (n := n)
  | cons c R ih =>
    convert (hc c).inter ih using 1
    ext x
    simp only [mem_compl_iff, mem_iUnion, List.mem_cons, exists_prop, mem_ofPred_eq, mem_inter_iff]
    constructor
    · exact fun h => ⟨fun h' => h ⟨c, .inl rfl, h'⟩, fun ⟨d, hd, h'⟩ => h ⟨d, .inr hd, h'⟩⟩
    · rintro ⟨h1, h2⟩ ⟨d, rfl | hd, h'⟩
      exacts [h1 h', h2 ⟨d, hd, h'⟩]

end SemialgSetR

theorem semialgSetR_iff {n : ℕ} {A : Set (Fin n → ℝ)} :
    SemialgSetR A ↔ Geo.SA Set.univ (fun x => x ∈ A) := by
  constructor
  · rintro ⟨region, rfl⟩
    have hs : ∀ t : MvPolynomial (Fin n) ℝ × Bool, Geo.SA Set.univ (fun x => SignCondR x t) := by
      rintro ⟨p, b⟩
      have hp : Geo.SA Set.univ (fun x : Fin n → ℝ => MvPolynomial.eval x p) :=
        Geo.SA.mv_eval p Geo.SA.self fun _ => SemialgMoments.R.constR _
      cases b
      · simp only [SignCondR]; sadef
      · simp only [SignCondR]; sadef
    have hc : ∀ c : List (MvPolynomial (Fin n) ℝ × Bool),
        Geo.SA Set.univ (fun x => ∀ t ∈ c, SignCondR x t) := by
      intro c
      induction c with
      | nil => simp only [List.not_mem_nil, false_imp_iff, implies_true]; exact Geo.SA.prop_const
      | cons t c ih => simp only [List.forall_mem_cons]; exact (hs t).and ih
    induction region with
    | nil => simp only [List.not_mem_nil, iUnion_false, iUnion_empty, mem_empty_iff_false]
             exact Geo.SA.prop_const
    | cons c R ih =>
      refine ((hc c).or ih).congr' fun x => ?_
      simp only [mem_iUnion, List.mem_cons, exists_prop, mem_ofPred_eq, exists_eq_or_imp]
  · intro h
    have h' := SemialgMoments.R.qf_univ h
    suffices H : ∀ p : (Fin n → ℝ) → Prop, Geo.SA.QF (RingHom.id ℝ) p → SemialgSetR {x | p x} from
      H _ h'
    intro p hp
    induction hp with
    | pos f =>
      convert SemialgSetR.sign (f, true) using 1
      ext x; simp [SignCondR, MvPolynomial.eval₂_id]
    | and _ _ ih ij => exact ih.inter ij
    | not _ ih => exact ih.compl

theorem semialgFunR_iff {n : ℕ} {f : (Fin n → ℝ) → ℂ} : SemialgFunR f ↔ Geo.SA Set.univ f := by
  unfold SemialgFunR
  rw [semialgSetR_iff]
  constructor
  · intro h
    rw [Geo.SA.graph_iff]
    let T : (Fin n → ℝ) × ℂ → (Fin (n + 2) → ℝ) := fun p =>
      Fin.append p.1 ![p.2.re, p.2.im]
    have hT : Geo.SA Set.univ T := by
      refine Geo.SA.pi fun i => ?_
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]; sadef
      · simp only [Fin.append_right]
        fin_cases i
        · simp; sadef
        · simp; sadef
    have h2 := h.comp hT
    refine h2.congr fun p => ?_
    simp [T, Complex.ext_iff, eq_comm]
  · intro h
    have h1 : Geo.SA Set.univ (fun y : Fin (n + 2) → ℝ => f fun i => y (Fin.castAdd 2 i)) :=
      h.comp (Geo.SA.pi fun i => Geo.SA.self.app _)
    simp only [mem_ofPred_eq]
    sadef

/-! ## Reduction to one pair -/

theorem SemialgPairR.exists_nice (P : SemialgPairR) :
    ∃ (M : ℕ) (f g : (Fin M → ℝ) → ℂ) (R : ℝ), SemialgMoments.R.Nice f g R ∧
      (∀ m, mom f g m = P.moment m) ∧
      ∀ B : Set ℂ, MeasurableSet B → ∫ x in f ⁻¹' B, g x = P.mass B := by
  classical
  have hf := fun i => semialgFunR_iff.1 (P.semialg_f i)
  have hg := fun i => semialgFunR_iff.1 (P.semialg_g i)
  obtain ⟨M, F, G, hF, hG, hp, -⟩ := SemialgMoments.R.sumFam P.N P.f P.g hf hg
  have hFm := SemialgMoments.R.measurable_of_sa hF
  have hGm := SemialgMoments.R.measurable_of_sa hG
  have hpow := fun m : ℕ => hp (fun s => s ^ m) fun i => P.integrable i m
  obtain ⟨R₀, hR₀⟩ := SemialgMoments.R.ess_bounded hF hG fun m => (hpow m).1
  obtain ⟨n, hn⟩ := exists_nat_ge (max R₀ 0)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  let f : (Fin M → ℝ) → ℂ := fun u => if ‖F u‖ ≤ n then F u else 0
  let g : (Fin M → ℝ) → ℂ := fun u => if ‖F u‖ ≤ n then G u else 0
  have hnsa : Geo.SA Set.univ (fun _ : Fin M → ℝ => (n : ℝ)) := Geo.SA.natCast n
  have hae : ∀ Φ : ℂ → ℂ, (fun u => Φ (f u) * g u) =ᵐ[volume] fun u => Φ (F u) * G u := by
    intro Φ
    filter_upwards [hR₀] with u hu
    simp only [f, g]
    split_ifs with h
    · rfl
    · have : G u = 0 := by
        by_contra h0
        exact h ((hu h0).trans ((le_max_left _ _).trans hn))
      rw [this, mul_zero, mul_zero]
  have h0 := (hpow 0).1.congr (hae fun s => s ^ 0).symm
  simp only [pow_zero, one_mul] at h0
  have hfs : Geo.SA Set.univ f := by simp only [f]; sadef
  refine ⟨M, f, g, n, ⟨hfs, by simp only [g]; sadef, fun u => ?_, h0⟩, fun m => ?_, fun B hB => ?_⟩
  · simp only [f]; split_ifs with h
    · exact h
    · simp
  · rw [mom, SemialgPairR.moment, ← (hpow m).2]
    exact integral_congr_ae (hae fun s => s ^ m)
  · have key : ∀ {n : ℕ} (T k : (Fin n → ℝ) → ℂ),
        (fun x => B.indicator (fun _ => (1 : ℂ)) (T x) * k x) = (T ⁻¹' B).indicator k := by
      intro n T k
      funext x
      by_cases h : T x ∈ B
      · rw [indicator_of_mem h, indicator_of_mem (show x ∈ T ⁻¹' B from h), one_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ T ⁻¹' B from h), zero_mul]
    have h1 := hp (B.indicator fun _ => 1) fun i => by
      rw [key]
      have := P.integrable i 0
      simp only [pow_zero, one_mul] at this
      exact this.indicator (SemialgMoments.R.measurable_of_sa (hf i) hB)
    have h2 := integral_congr_ae (hae (B.indicator fun _ => 1))
    rw [h1.2] at h2
    simp only [key] at h2
    rw [integral_indicator (SemialgMoments.R.measurable_of_sa hfs hB)] at h2
    rw [h2, SemialgPairR.mass]
    exact Finset.sum_congr rfl fun i _ => integral_indicator (SemialgMoments.R.measurable_of_sa (hf i) hB)

/-! ## The growth theorem -/

/-- The moments of a semialgebraic pair over `ℝ` grow at most exponentially. -/
theorem SemialgPairR.moment_bound (P : SemialgPairR) :
    ∃ C R : ℝ, 0 ≤ R ∧ ∀ m, ‖P.moment m‖ ≤ C * R ^ m := by
  obtain ⟨M, f, g, R, hn, hm, -⟩ := P.exists_nice
  refine ⟨∫ x, ‖g x‖, R, hn.nonneg, fun m => ?_⟩
  rw [← hm m, mul_comm]
  exact norm_moment_le hn.meas_f hn.bd hn.int_g m

/-- **The growth theorem over `ℝ`** (paper, Theorem 1.8). -/
theorem theorem_growth_real (P : SemialgPairR) :
    limsupRoot P.moment = 0 ↔ ∃ m₀, ∀ m ≥ m₀, P.moment m = 0 := by
  refine ⟨fun h => ?_, limsupRoot_eventually_zero⟩
  obtain ⟨C, R, hR, hb⟩ := P.moment_bound
  obtain ⟨M, f, g, R', hn, hm, -⟩ := P.exists_nice
  obtain ⟨m₀, h₀⟩ := growth_nice_real hn.sa_f hn.sa_g hn.bd hn.int_g fun ε hε => by
    obtain ⟨C', -, hC'⟩ := bound_of_limsupRoot_lt hb hR (h.trans_lt hε)
    exact ⟨C', fun m => by rw [hm]; exact hC' m⟩
  exact ⟨m₀, fun m hm' => by rw [← hm]; exact h₀ m hm'⟩

/-! ## Polynomials on cubes -/

theorem sa_evR_real {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : Geo.SA Set.univ (evR f) :=
  Geo.SA.mv_eval f (Geo.SA.pi fun i => (Geo.SA.self.app i).ofReal) fun _ => SemialgMoments.R.constC _

theorem continuous_evR_real {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : Continuous (evR f) :=
  (MvPolynomial.continuous_eval f).comp (by fun_prop)

/-- The semialgebraic pair of polynomials `f_i`, `h_i` on the cubes `[0,1]^{n_i}`. -/
def polyPairR {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ) : SemialgPairR where
  r := r
  N := n
  f i := evR (f i)
  g i := (Icc 0 1).indicator (evR (h i))
  semialg_f i := semialgFunR_iff.2 (sa_evR_real (f i))
  semialg_g i := semialgFunR_iff.2 (by
    have h1 := sa_evR_real (h i)
    have h2 : Geo.SA Set.univ (fun x : Fin (n i) → ℝ => if ∀ j, 0 ≤ x j ∧ x j ≤ 1 then
        evR (h i) x else 0) := by sadef
    refine h2.congr fun x => ?_
    simp only [indicator, mem_Icc, Pi.le_def, ← forall_and, Pi.zero_apply, Pi.one_apply])
  integrable i m := by
    have hc : Continuous fun x : Fin (n i) → ℝ => evR (f i) x ^ m * evR (h i) x :=
      ((continuous_evR_real _).pow m).mul (continuous_evR_real _)
    have : IntegrableOn (fun x => evR (f i) x ^ m * evR (h i) x) (Icc (0 : Fin (n i) → ℝ) 1) volume :=
      hc.continuousOn.integrableOn_compact isCompact_Icc
    refine ((integrable_indicator_iff measurableSet_Icc).2 this).congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Icc (0 : Fin (n i) → ℝ) 1 <;> simp [hx]

theorem polyPairR_moment {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ) :
    (polyPairR f h).moment = polyMoment f h := by
  funext m
  change ∑ i : Fin r, ∫ x, evR (f i) x ^ m * (Icc 0 1).indicator (evR (h i)) x = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  by_cases hx : x ∈ Icc (0 : Fin (n i) → ℝ) 1 <;> simp [hx]

/-- The growth theorem for polynomials with complex coefficients on cubes. -/
theorem poly_growth {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)
    (hlim : limsupRoot (polyMoment f h) = 0) : ∃ m₀, ∀ m ≥ m₀, polyMoment f h m = 0 := by
  rw [← polyPairR_moment] at hlim ⊢
  exact (theorem_growth_real _).1 hlim

end SemialgMoments

end
