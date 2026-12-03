module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Orbital Counting Versus Ball Volume on Cartan-Hadamard Manifolds (MathOverflow #291593)

Full geometric resolution of MathOverflow #291593 (`user50806`), establishing the sharp
`1/4`-pinching dichotomy, finitely generated and cyclic counterexamples, and constant-curvature
real hyperbolic Schottky counterexamples (`hyperbolic_schottky_counterexample`).
-/

@[expose] public section

set_option maxSynthPendingDepth 3

namespace Mathoverflow291593

open Real (exp_le_one_iff exp_lt_one_iff exp_le_exp exp_lt_exp exp_nat_mul exp_add exp_sub
  exp_neg exp_mul exp_pos exp_zero exp_log exp_bound one_le_exp add_one_le_exp
  sum_le_exp_of_nonneg continuous_exp tendsto_exp_neg_atTop_nhds_zero tendsto_exp_atTop
  hasDerivAt_exp exp sqrt_le_sqrt sqrt_lt_sqrt sqrt_nonneg sqrt_pos sqrt_sq_eq_abs sqrt_sq
  sq_sqrt sqrt_one lt_sqrt_of_sq_lt continuous_sqrt sqrt log_le_iff_le_exp log_le_log log_exp
  log_mul log_div log_nonneg log cosh_sq_sub_sinh_sq cosh_pos cosh_sub continuous_cosh cosh
  continuous_sinh sinh rpow_le_rpow_of_exponent_le rpow_le_rpow rpow_natCast rpow_add rpow_mul
  rpow_neg rpow_nonneg mul_rpow inv_rpow volume_real_Icc_of_le norm_eq_abs norm_of_nonneg)
open Finset (sum_congr sum_const sum_le_sum_of_subset_of_nonneg sum_le_sum sum_nonneg
  sum_add_distrib sum_sub_distrib sum_eq_zero sum_eq_single sum_insert sum_range_succ
  sum_range_zero sum_biUnion sum_image sum_filter sum_product_right sum_bij mul_sum sum_mul
  prod_const prod_le_prod prod_mul_distrib mem_range mem_filter mem_map mem_biUnion mem_product
  mem_erase mem_insert card_univ card_filter_le card_insert_le inf'_le filter_biUnion
  disjoint_filter_filter)
open ENNReal (ofReal_lt_ofReal_iff ofReal_le_ofReal ofReal_mul ofReal_pos ofReal_prod_of_nonneg
  toReal_ofReal toReal_nonneg toReal_mono toReal_mul ofReal)
open FreeGroup (isReduced_cons_cons isReduced_toWord IsReduced mk_toWord lift_mk of_injective)
open Multiplicative (toAdd ofAdd)
open ContinuousLinearMap (inCoordinates)
open Function (Injective)
open Int (natCast_natAbs natAbs_ne_zero natAbs)
open Filter (eventually_atTop frequently_atTop)
open EuclideanSpace (single)
open Nat (lt_floor_add_one ceil_lt_add_one floor_le le_floor le_ceil lt_succ_of_le succ_le_succ
  one_le_iff_ne_zero one_le_floor_iff)
open Fintype (card_fin card_pi card_prod card_bool equivFin piFinset mem_piFinset)
open List (mem_cons_self mem_cons_of_mem mem_cons cons_ne_nil ne_nil_of_mem length_singleton
  length_cons length_pos_iff ofFn_get get_mem)

/-- Standard `n`-dimensional Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)
lemma mul_le_l {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  mul_le_mul_of_nonneg_left h hc
lemma mul_le_r {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc
lemma div_le_l {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (h : c ≤ b) : a / b ≤ a / c :=
  div_le_div_of_nonneg_left ha hc h
lemma div_le_r {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c :=
  div_le_div_of_nonneg_right h hc

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped Bundle ContDiff ENNReal Topology

/-! ### Section 1: Textbook Riemannian, Cartan-Hadamard, and orbital counting definitions -/

/-- A vector field `X` on a smooth `n`-manifold `M` is `C^∞` smooth as a section of the tangent
bundle. -/
def IsSmoothVectorField (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (X : (x : M) → TangentSpace (𝓡 n) x) : Prop :=
  ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
    (fun x : M => (X x : TangentBundle (𝓡 n) M))

/-- Riemann curvature operator `R(X, Y) Z = ∇_X(∇_Y Z) - ∇_Y(∇_X Z) - ∇_{[X, Y]} Z`. -/
noncomputable def riemannCurvature (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _))
    (X Y Z : (x : M) → TangentSpace (𝓡 n) x) (x : M) : TangentSpace (𝓡 n) x :=
  cov (fun y => cov Z y (Y y)) x (X x) - cov (fun y => cov Z y (X y)) x (Y x) -
    cov Z x (VectorField.mlieBracket (𝓡 n) X Y x)

/-- Metric-compatible and torsion-free (Levi-Civita) connection on the tangent bundle. -/
def IsLeviCivitaConnection (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)) : Prop :=
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  cov.IsMetricCompatible ∧ cov.torsion = 0

/-- The Gram area-squared `‖v‖^2 ‖w‖^2 - ⟪v, w⟫^2` of a pair of tangent vectors `v, w`. -/
noncomputable def planeAreaSq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v w : V) : ℝ :=
  @inner ℝ V _ v v * @inner ℝ V _ w w - (@inner ℝ V _ v w) ^ 2

/-- Nonpositive sectional curvature `K(σ) ≤ 0` on all nondegenerate tangent 2-planes. -/
def HasNonposSectionalCurvature (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)] : Prop :=
  ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _),
    IsLeviCivitaConnection n cov ∧ ∀ X Y : (x : M) → TangentSpace (𝓡 n) x,
        IsSmoothVectorField n X → IsSmoothVectorField n Y →
          ∀ x : M, @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov X Y Y x) (X x) ≤ 0

/-- Two-sided sectional curvature pinching `k₁ ≤ K(σ) ≤ k₂` on all tangent 2-planes. -/
def HasPinchedSectionalCurvature (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    (k₁ k₂ : ℝ) : Prop :=
  ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _),
    IsLeviCivitaConnection n cov ∧ ∀ X Y : (x : M) → TangentSpace (𝓡 n) x,
        IsSmoothVectorField n X → IsSmoothVectorField n Y → ∀ x : M, k₁ * planeAreaSq (X x) (Y x) ≤
              @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov X Y Y x) (X x) ∧
            @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov X Y Y x) (X x) ≤
              k₂ * planeAreaSq (X x) (Y x)

/-- Constant sectional curvature `K(σ) = k` on all nondegenerate tangent 2-planes. -/
def HasConstantSectionalCurvature (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    (k : ℝ) : Prop :=
  ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _),
    IsLeviCivitaConnection n cov ∧ ∀ X Y : (x : M) → TangentSpace (𝓡 n) x,
        IsSmoothVectorField n X → IsSmoothVectorField n Y → ∀ x : M,
            @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov X Y Y x) (X x) =
              k * planeAreaSq (X x) (Y x)

/-- Cartan-Hadamard `n`-manifold: complete, connected, simply connected, and `K ≤ 0`. -/
def IsCartanHadamardManifold (n : ℕ) (M : Type*) [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    [IsRiemannianManifold (𝓡 n) M] : Prop :=
  CompleteSpace M ∧ ConnectedSpace M ∧ SimplyConnectedSpace M ∧ HasNonposSectionalCurvature n M

/-- Canonical Riemannian volume measure predicate on a smooth Riemannian `n`-manifold. -/
def IsRiemannianVolume (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ s : Set M, MeasurableSet s → s ⊆ e.source →
    μ s = ∫⁻ y in e '' s, ofReal (sqrt ((Matrix.of fun i j : Fin n =>
        @inner ℝ (TangentSpace (𝓡 n) (e.symm y)) _ (mfderiv (𝓡 n) (𝓡 n) e.symm y (single i 1))
          (mfderiv (𝓡 n) (𝓡 n) e.symm y (single j 1))).det))

/-- Properly discontinuous (discrete) subgroup `Γ ≤ (M ≃ᵢ M)`. -/
def IsDiscreteIsometrySubgroup {M : Type*} [MetricSpace M] (Γ : Subgroup (M ≃ᵢ M)) : Prop :=
  ∀ ⦃K L : Set M⦄, IsCompact K → IsCompact L → {γ : Γ | (⇑γ.1 '' K ∩ L).Nonempty}.Finite

/-- Cocompact discrete isometry subgroup `Γ ≤ (M ≃ᵢ M)`. -/
def IsCocompactIsometrySubgroup {M : Type*} [MetricSpace M] (Γ : Subgroup (M ≃ᵢ M)) : Prop :=
  ∃ x : M, ∃ D : ℝ, 0 < D ∧ ∀ y : M, ∃ γ : Γ, dist (γ.1 x) y ≤ D

/-- The orbital counting function `N_Γ(x, ρ) = #{γ ∈ Γ : dist x (γ x) ≤ ρ}`. -/
noncomputable def orbitalCount {M : Type*} [MetricSpace M]
    (Γ : Subgroup (M ≃ᵢ M)) (x : M) (ρ : ℝ) : ℕ :=
  Set.ncard {γ : Γ | dist x (γ.1 x) ≤ ρ}

/-- The Riemannian volume `V(x, ρ) = Vol(B(x, ρ))` of the open metric ball of radius `ρ` centered
at `x`. -/
noncomputable def ballVolume {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (x : M) (ρ : ℝ) : ℝ :=
  (μ (Metric.ball x ρ)).toReal

/-- The normalized orbital counting ratio `N_Γ(x, ρ) / V(x, ρ)`. -/
noncomputable def orbitalVolumeRatio {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (Γ : Subgroup (M ≃ᵢ M)) (x : M) (ρ : ℝ) : ℝ :=
  (orbitalCount Γ x ρ : ℝ) / ballVolume μ x ρ

/-- Eventual quasi-decreasing property of `N_Γ(x, ρ) / V(x, ρ)` (MathOverflow #291593). -/
def IsOrbitalVolumeQuasiDecreasing {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (Γ : Subgroup (M ≃ᵢ M)) (x : M) : Prop :=
  ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₀ ≤ ρ₁ → ρ₁ ≤ ρ₂ →
      orbitalVolumeRatio μ Γ x ρ₂ ≤ C * orbitalVolumeRatio μ Γ x ρ₁

/-- Asymptotic equivalence of `F : ℝ → ℝ` to an eventually positive nonincreasing profile. -/
def IsAsymptoticallyDecreasing (F : ℝ → ℝ) : Prop :=
  ∃ G : ℝ → ℝ, Antitone G ∧ (∀ᶠ ρ in atTop, 0 < G ρ) ∧ Tendsto (fun ρ => F ρ / G ρ) atTop (nhds 1)

/-- Poincaré critical exponent `δ(Γ) = inf {s ≥ 0 : ∑_{γ ∈ Γ} exp (-s d(x, γ x)) < ∞}`. -/
noncomputable def criticalExponent {M : Type*} [MetricSpace M]
    (Γ : Subgroup (M ≃ᵢ M)) (x : M) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ Summable (fun γ : Γ => exp (-s * dist x (γ.1 x)))}


/-! ### Multi-warped and hyperbolic manifold definitions -/


/-- Radius-dependent ball volumes `V(x, ρ) = V(y, ρ)` with `0 < V(x, ρ) < ∞` for `ρ > 0`. -/
def HasHomogeneousBalls {M : Type*} [MetricSpace M] [MeasurableSpace M] (μ : Measure M) : Prop :=
  (∀ (x y : M) {r : ℝ}, 0 < r → μ (Metric.ball x r) = μ (Metric.ball y r)) ∧
    ∀ (x : M) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤

/-- Smooth warping profiles `w : Fin m → ℝ → ℝ` with `w_i(0) = 0`. -/
structure WarpingData (m : ℕ) where
  /-- The logarithmic horospherical warping profile `w_i : ℝ → ℝ` of the `i`-th fiber factor. -/
  w : Fin m → ℝ → ℝ
  /-- Each warping profile `w_i` is `C^∞` smooth on `ℝ`. -/
  smooth : ∀ i : Fin m, ContDiff ℝ ∞ (w i)

/-- The `(m + 1)`-dimensional multi-warped smooth manifold `ℝ × ℝ^m` for `W : WarpingData m`. -/
structure WarpedSpace {m : ℕ} (_W : WarpingData m) where
  /-- The underlying coordinate vector in `ℝ^{m + 1}`. -/
  coords : EuclideanSpace ℝ (Fin (m + 1))

section WarpedManifold

variable {m : ℕ} (W : WarpingData m)

/-- Global topology on `WarpedSpace W` induced from `EuclideanSpace ℝ (Fin (m + 1))`. -/
instance instTopologicalSpaceWarpedSpace : TopologicalSpace (WarpedSpace W) :=
  TopologicalSpace.induced WarpedSpace.coords inferInstance

/-- The canonical global coordinate homeomorphism `WarpedSpace W ≃ₜ EuclideanSpace ℝ (Fin (m +
1))`. -/
def wChart : WarpedSpace W ≃ₜ EuclideanSpace ℝ (Fin (m + 1)) where
  toFun := WarpedSpace.coords
  invFun := WarpedSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id
instance instChartedSpaceWarpedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) (WarpedSpace W) where
  atlas := {(wChart W).toOpenPartialHomeomorph}
  chartAt _ := (wChart W).toOpenPartialHomeomorph
  mem_chart_source _ := trivial
  chart_mem_atlas _ := rfl
instance instIsManifoldWarpedSpace : IsManifold (𝓡 (m + 1)) ∞ (WarpedSpace W) where
  compatible := by
    intro e e' he he'
    have h1 : e = (wChart W).toOpenPartialHomeomorph := he
    have h2 : e' = (wChart W).toOpenPartialHomeomorph := he'
    subst h1 h2
    have htrans : (wChart W).toOpenPartialHomeomorph.symm.trans
        (wChart W).toOpenPartialHomeomorph =
        OpenPartialHomeomorph.refl (Euc (m + 1)) := by
      ext y <;> simp
    rw [htrans]; exact (contDiffGroupoid ∞ (𝓡 (m + 1))).id_mem
instance instT3SpaceWarpedSpace : T3Space (WarpedSpace W) := (wChart W).isEmbedding.t3Space
instance instSecondCountableWarpedSpace : SecondCountableTopology (WarpedSpace W) :=
  (wChart W).secondCountableTopology
instance instConnectedSpaceWarpedSpace : ConnectedSpace (WarpedSpace W) :=
  (wChart W).symm.surjective.connectedSpace (wChart W).symm.continuous
instance instSimplyConnectedSpaceWarpedSpace : SimplyConnectedSpace (WarpedSpace W) :=
  ContinuousMap.HomotopyEquiv.simplyConnectedSpace
    (hY := @SimplyConnectedSpace.ofContractible (EuclideanSpace ℝ (Fin (m + 1))) _
      RealTopologicalVectorSpace.contractibleSpace)
    (wChart W).toHomotopyEquiv
instance instMeasurableSpaceWarpedSpace : MeasurableSpace (WarpedSpace W) := borel (WarpedSpace W)
instance instBorelSpaceWarpedSpace : BorelSpace (WarpedSpace W) := ⟨rfl⟩

/-- Coordinate projection `k : Fin (m + 1)` as a continuous linear functional on `ℝ^{m + 1}`. -/
noncomputable def pCLM (n : ℕ) (k : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

@[simp]
lemma pCLM_ap {n : ℕ} (k : Fin n) (v : EuclideanSpace ℝ (Fin n)) : pCLM n k v = v.ofLp k := rfl

/-- Rank-one symmetric bilinear form `(ξ, η) ↦ ξ_k * η_k` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordBilinCLM (n : ℕ) (k : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℝ (pCLM n k)).comp (pCLM n k)

@[simp]
lemma coordBilinCLM_apply {n : ℕ} (k : Fin n) (v w : EuclideanSpace ℝ (Fin n)) :
    coordBilinCLM n k v w = v.ofLp k * w.ofLp k := by
  simp [coordBilinCLM, mul_comm]

/-- Diagonal warped metric bilinear form `g_u` on `ℝ^{m + 1}` at radial coordinate `u`. -/
noncomputable def wInn (u : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  coordBilinCLM (m + 1) 0 + ∑ i : Fin m, exp (-2 * W.w i u) • coordBilinCLM (m + 1) i.succ
lemma wInn_ap (u : ℝ) (ξ η : EuclideanSpace ℝ (Fin (m + 1))) : wInn W u ξ η = ξ.ofLp 0 * η.ofLp 0 +
        ∑ i : Fin m, exp (-2 * W.w i u) * (ξ.ofLp i.succ * η.ofLp i.succ) := by
  simp [wInn]

/-- Rank-one scaling `r ↦ r • coordBilinCLM n k` as a continuous linear map. -/
noncomputable def scaleCoordBilinCLM (n : ℕ) (k : Fin n) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (coordBilinCLM n k)
lemma cDiff_wInn : ContDiff ℝ ∞ (wInn W) := by
  let _ : NormedAddCommGroup (Euc (m + 1) →L[ℝ] Euc (m + 1) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (Euc (m + 1) →L[ℝ] Euc (m + 1) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  have heq : wInn W = fun u : ℝ => coordBilinCLM (m + 1) 0 +
        ∑ i : Fin m, scaleCoordBilinCLM (m + 1) i.succ (exp (-2 * W.w i u)) := rfl
  rw [heq]
  have hsum : ∀ s : Finset (Fin m), ContDiff ℝ ∞ (fun u : ℝ =>
      ∑ i ∈ s, scaleCoordBilinCLM (m + 1) i.succ (exp (-2 * W.w i u))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]; exact contDiff_const
    | insert i s his ih =>
      have hi : ContDiff ℝ ∞ (fun u : ℝ =>
          scaleCoordBilinCLM (m + 1) i.succ (exp (-2 * W.w i u))) :=
        (scaleCoordBilinCLM (m + 1) i.succ).contDiff.comp
          (Real.contDiff_exp.comp ((contDiff_const (c := (-2 : ℝ))).mul (W.smooth i)))
      have hfeq : (fun u : ℝ =>
          ∑ j ∈ insert i s, scaleCoordBilinCLM (m + 1) j.succ (exp (-2 * W.w j u))) =
          fun u : ℝ => scaleCoordBilinCLM (m + 1) i.succ (exp (-2 * W.w i u)) +
            ∑ j ∈ s, scaleCoordBilinCLM (m + 1) j.succ (exp (-2 * W.w j u)) :=
        funext fun _ => sum_insert his
      rw [hfeq]; exact hi.add ih
  exact contDiff_const.add (hsum Finset.univ)
lemma wTriv_snd (p q : WarpedSpace W) (v : TangentSpace (𝓡 (m + 1)) q) :
    (trivializationAt (EuclideanSpace ℝ (Fin (m + 1))) (TangentSpace (𝓡 (m + 1))) p
      ⟨q, v⟩).2 = (v : Euc (m + 1)) := by
  have h := congrArg Prod.snd (TangentBundle.trivializationAt_apply (I := 𝓡 (m + 1)) p ⟨q, v⟩)
  dsimp only at h
  have hwr : (((chartAt (EuclideanSpace ℝ (Fin (m + 1))) p).extend (𝓡 (m + 1))) ∘
      ((chartAt (EuclideanSpace ℝ (Fin (m + 1))) q).extend (𝓡 (m + 1))).symm) = id := rfl
  have hrg : Set.range (𝓡 (m + 1)) = Set.univ := by simp
  rw [h, hwr, hrg, fderivWithin_univ, fderiv_id]
  rfl
lemma wMet_sym (p : WarpedSpace W) (ξ η : TangentSpace (𝓡 (m + 1)) p) :
    wInn W (p.coords.ofLp 0) ξ η = wInn W (p.coords.ofLp 0) η ξ := by
  let a : Euc (m + 1) := ξ
  let b : Euc (m + 1) := η
  change wInn W (p.coords.ofLp 0) a b = wInn W (p.coords.ofLp 0) b a
  rw [wInn_ap, wInn_ap]; simp only [mul_comm]
lemma wMet_pos (p : WarpedSpace W) (ξ : TangentSpace (𝓡 (m + 1)) p) (hξ : ξ ≠ 0) :
    0 < wInn W (p.coords.ofLp 0) ξ ξ := by
  let a : Euc (m + 1) := ξ
  change 0 < wInn W (p.coords.ofLp 0) a a; rw [wInn_ap]
  have hS : ∀ i : Fin m, 0 ≤ exp (-2 * W.w i (p.coords.ofLp 0)) *
      (a.ofLp i.succ * a.ofLp i.succ) := fun _ => mul_nonneg (exp_pos _).le (mul_self_nonneg _)
  have hne : ∃ k : Fin (m + 1), a.ofLp k ≠ 0 := by
    by_contra h; apply hξ; change a = 0; ext k; exact Classical.not_not.mp fun hk => h ⟨k, hk⟩
  rcases hne with ⟨k, hk⟩
  exact Fin.cases (fun h => add_pos_of_pos_of_nonneg (mul_self_pos.mpr h)
      (sum_nonneg fun j _ => hS j))
    (fun i hi => add_pos_of_nonneg_of_pos (mul_self_nonneg _) (Finset.sum_pos' (fun j _ => hS j)
      ⟨i, Finset.mem_univ i, mul_pos (exp_pos _) (mul_self_pos.mpr hi)⟩)) k hk
lemma wMet_vN (p : WarpedSpace W) : Bornology.IsVonNBounded ℝ
    {ξ : TangentSpace (𝓡 (m + 1)) p | wInn W (p.coords.ofLp 0) ξ ξ < 1} := by
  let u : ℝ := p.coords.ofLp 0
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (Fin.cases (1 : ℝ) fun i : Fin m => exp (-2 * W.w i u))
  have hcp : 0 < c := (Finset.lt_inf'_iff _).mpr fun k _ =>
    Fin.cases zero_lt_one (fun i => exp_pos (-2 * W.w i u)) k
  have hcl : ∀ k : Fin (m + 1), c ≤ Fin.cases (1 : ℝ) (fun i : Fin m => exp (-2 * W.w i u)) k :=
    fun k => inf'_le _ (Finset.mem_univ k)
  refine (NormedSpace.isVonNBounded_ball ℝ (Euc (m + 1)) (sqrt (1 / c))).subset fun ξ hξ => ?_
  let a : Euc (m + 1) := ξ
  have hlt : wInn W u a a < 1 := hξ
  have hns : c * ‖a‖ ^ 2 ≤ wInn W u a a := by
    rw [EuclideanSpace.norm_eq, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_succ, mul_add, mul_sum, wInn_ap]
    have h0 : c * ‖a.ofLp 0‖ ^ 2 ≤ 1 * (a.ofLp 0 * a.ofLp 0) := by
      rw [norm_eq_abs, sq_abs, sq]; exact mul_le_r (hcl 0) (mul_self_nonneg _)
    have hs : ∑ i : Fin m, c * ‖a.ofLp i.succ‖ ^ 2 ≤
        ∑ i : Fin m, exp (-2 * W.w i u) * (a.ofLp i.succ * a.ofLp i.succ) :=
      sum_le_sum fun i _ => by
        rw [norm_eq_abs, sq_abs, sq]; exact mul_le_r (hcl i.succ) (mul_self_nonneg _)
    linarith
  change a ∈ Metric.ball (0 : Euc (m + 1)) (sqrt (1 / c)); rw [mem_ball, dist_zero_right]
  exact lt_sqrt_of_sq_lt ((lt_div_iff₀ hcp).mpr (by rw [mul_comm]; linarith))
lemma wMet_sm : ContMDiff (𝓡 (m + 1)) ((𝓡 (m + 1)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)) ∞
      (fun p : WarpedSpace W => TotalSpace.mk'
        (E := fun r : WarpedSpace W =>
          TangentSpace (𝓡 (m + 1)) r →L[ℝ] TangentSpace (𝓡 (m + 1)) r →L[ℝ] ℝ)
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) p
        (wInn W (p.coords.ofLp 0))) := fun p => by
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have hco : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ (fun q : WarpedSpace W => q.coords) :=
    contMDiff_iff.mpr ⟨continuous_induced_dom, fun _ _ => contDiffOn_id⟩
  refine (((cDiff_wInn W).comp (pCLM (m + 1) 0).contDiff).contDiffAt.contMDiffAt.comp p
    hco.contMDiffAt).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  ext ξ η
  let tr := trivializationAt (EuclideanSpace ℝ (Fin (m + 1))) (TangentSpace (𝓡 (m + 1))) p
  have hmem : q ∈ tr.baseSet := mem_univ q
  have hsymm : ∀ v : EuclideanSpace ℝ (Fin (m + 1)),
      tr.symmL ℝ q v = (v : TangentSpace (𝓡 (m + 1)) q) := fun v =>
    (tr.linearEquivAt ℝ q hmem).injective (by
      have h := tr.continuousLinearMapAt_symmL (R := ℝ) hmem v
      rw [Trivialization.continuousLinearMapAt_apply, tr.coe_linearMapAt_of_mem hmem] at h
      exact h.trans (wTriv_snd W p q v).symm)
  have h1s := congrArg (fun z => z.2 ξ η) (hom_trivializationAt_apply (σ := RingHom.id ℝ)
    (F₁ := EuclideanSpace ℝ (Fin (m + 1)))
    (E₁ := (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _))
    (F₂ := EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (E₂ := fun r : WarpedSpace W => TangentSpace (𝓡 (m + 1)) r →L[ℝ] ℝ)
    p ⟨q, wInn W (q.coords.ofLp 0)⟩)
  have h2 : ∀ α : TangentSpace (𝓡 (m + 1)) q →L[ℝ] ℝ,
      (trivializationAt (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
        (fun r : WarpedSpace W => TangentSpace (𝓡 (m + 1)) r →L[ℝ] ℝ) p ⟨q, α⟩).2 η =
        α (tr.symmL ℝ q η) := fun α => by
    have hhs := congrArg (fun z => z.2 η) (hom_trivializationAt_apply (σ := RingHom.id ℝ)
      (F₁ := EuclideanSpace ℝ (Fin (m + 1)))
      (E₁ := (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _))
      (F₂ := ℝ) (E₂ := fun _ : WarpedSpace W => ℝ) p ⟨q, α⟩)
    dsimp only [inCoordinates, ContinuousLinearMap.comp_apply] at hhs
    rw [hhs, Trivialization.continuousLinearMapAt_apply,
      (trivializationAt ℝ (fun _ : WarpedSpace W => ℝ) p).coe_linearMapAt_of_mem
        (show q ∈ (trivializationAt ℝ (fun _ : WarpedSpace W => ℝ) p).baseSet from mem_univ q)]
    rfl
  dsimp only [inCoordinates, ContinuousLinearMap.comp_apply] at h1s
  rw [h1s, Trivialization.continuousLinearMapAt_apply,
    (trivializationAt (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
      (fun r : WarpedSpace W => TangentSpace (𝓡 (m + 1)) r →L[ℝ] ℝ) p).coe_linearMapAt_of_mem
      (by simp [mem_univ])]
  refine (h2 _).trans ?_
  change wInn W (q.coords.ofLp 0) (tr.symmL ℝ q ξ) (tr.symmL ℝ q η) =
    wInn W (q.coords.ofLp 0) ξ η
  rw [hsymm ξ, hsymm η]
/-- Smooth Riemannian metric tensor on `WarpedSpace W`. -/
noncomputable def warpedRiemannianMetric :
    ContMDiffRiemannianMetric (𝓡 (m + 1)) ∞ (EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _) where
  inner p := wInn W (p.coords.ofLp 0)
  symm := wMet_sym W
  pos := wMet_pos W
  isVonNBounded := wMet_vN W
  contMDiff := wMet_sm W
noncomputable instance instRiemannianBundleWarpedSpace :
    RiemannianBundle (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _) :=
  ⟨(warpedRiemannianMetric W).toRiemannianMetric⟩
instance instIsContMDiffRiemannianBundleWarpedSpace :
    IsContMDiffRiemannianBundle (𝓡 (m + 1)) ∞ (EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _) :=
  ⟨(warpedRiemannianMetric W).inner, (warpedRiemannianMetric W).contMDiff, fun _ _ _ => rfl⟩
instance instIsContinuousRiemannianBundleWarpedSpace :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _) :=
  ⟨(warpedRiemannianMetric W).inner, (warpedRiemannianMetric W).contMDiff.continuous,
    fun _ _ _ => rfl⟩
lemma wInner (p : WarpedSpace W) (ξ η : TangentSpace (𝓡 (m + 1)) p) :
    @inner ℝ (TangentSpace (𝓡 (m + 1)) p) _ ξ η = (ξ : EuclideanSpace ℝ (Fin (m + 1))).ofLp 0 *
          (η : EuclideanSpace ℝ (Fin (m + 1))).ofLp 0 +
        ∑ i : Fin m, exp (-2 * W.w i (p.coords.ofLp 0)) *
          ((ξ : EuclideanSpace ℝ (Fin (m + 1))).ofLp i.succ *
            (η : EuclideanSpace ℝ (Fin (m + 1))).ofLp i.succ) :=
  wInn_ap W (p.coords.ofLp 0)
    (ξ : EuclideanSpace ℝ (Fin (m + 1))) (η : EuclideanSpace ℝ (Fin (m + 1)))
lemma wNorm (p : WarpedSpace W) (ξ : TangentSpace (𝓡 (m + 1)) p) : ‖ξ‖ = sqrt
      ((ξ : EuclideanSpace ℝ (Fin (m + 1))).ofLp 0 ^ 2 +
        ∑ i : Fin m, exp (-2 * W.w i (p.coords.ofLp 0)) *
          (ξ : EuclideanSpace ℝ (Fin (m + 1))).ofLp i.succ ^ 2) := by
  rw [norm_eq_sqrt_real_inner, wInner]; simp only [sq]
lemma wSm_coords : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ (fun q : WarpedSpace W => q.coords) :=
  contMDiff_iff.mpr ⟨continuous_induced_dom, fun _ _ => contDiffOn_id⟩
lemma wSm_mk : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞
      (fun y : Euc (m + 1) => (⟨y⟩ : WarpedSpace W)) :=
  contMDiff_iff.mpr ⟨(wChart W).symm.continuous, fun _ _ => contDiffOn_id⟩
lemma warped_mfderiv_mk_apply (y v : Euc (m + 1)) : (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
      (fun z : Euc (m + 1) => (⟨z⟩ : WarpedSpace W)) y v :
      Euc (m + 1)) = v := by
  let mkW : Euc (m + 1) → WarpedSpace W := fun z => ⟨z⟩
  have hmd : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) mkW y :=
    (wSm_mk W).contMDiffAt.mdifferentiableAt (by simp)
  have hdef : (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) mkW y v : Euc (m + 1)) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) y mkW)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) y y) v := by
    classical
    have hif : (if MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) mkW y then
        fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) y mkW)
          (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) y y) else 0) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) y mkW)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) y y) := if_pos hmd
    exact congrArg (fun L => L v) hif
  have hwr : writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) y mkW = id := rfl
  have hrg : Set.range (𝓡 (m + 1)) = Set.univ := by simp
  rw [hdef, hwr, hrg, fderivWithin_univ, fderiv_id]
  rfl
lemma warped_mfderiv_coords_apply (p : WarpedSpace W) (ξ : TangentSpace (𝓡 (m + 1)) p) :
    (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (fun q : WarpedSpace W => q.coords) p ξ :
      Euc (m + 1)) = (ξ : Euc (m + 1)) := by
  let coW : WarpedSpace W → Euc (m + 1) := fun q => q.coords
  have hmd : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) coW p :=
    (wSm_coords W).contMDiffAt.mdifferentiableAt (by simp)
  have hdef : (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) coW p ξ : Euc (m + 1)) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) p coW)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p)
        (ξ : Euc (m + 1)) := by
    classical
    have hif : (if MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) coW p then
        fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) p coW)
          (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p) else 0) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) p coW)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p) := if_pos hmd
    exact congrArg (fun L => L (ξ : Euc (m + 1))) hif
  have hwr : writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) p coW = id := rfl
  have hrg : Set.range (𝓡 (m + 1)) = Set.univ := by simp
  rw [hdef, hwr, hrg, fderivWithin_univ, fderiv_id]
  rfl
lemma wMfd_real {g : WarpedSpace W → ℝ} {p : WarpedSpace W}
    (hgc : DifferentiableAt ℝ (fun y : Euc (m + 1) => g ⟨y⟩) p.coords)
    (ξ : TangentSpace (𝓡 (m + 1)) p) :
    (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g p ξ : ℝ) = fderiv ℝ (fun y : Euc (m + 1) => g ⟨y⟩) p.coords
        (ξ : Euc (m + 1)) := by
  let gc : Euc (m + 1) → ℝ := fun y => g ⟨y⟩
  have hmd : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g p :=
    (mdifferentiableAt_iff_differentiableAt.mpr hgc).comp p
      ((wSm_coords W).contMDiffAt.mdifferentiableAt (by simp))
  have hdef : (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g p ξ : ℝ) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) p g)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p)
        (ξ : Euc (m + 1)) := by
    classical
    have hif : (if MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g p then
        fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) p g)
          (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p) else 0) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) p g)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p) := if_pos hmd
    exact congrArg (fun L => L (ξ : Euc (m + 1))) hif
  have hwr : writtenInExtChartAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) p g = gc := rfl
  have hrg : Set.range (𝓡 (m + 1)) = Set.univ := by simp
  have hex : extChartAt (𝓡 (m + 1)) p p = p.coords := rfl
  rw [hdef, hwr, hrg, fderivWithin_univ, hex]
lemma wMfd_one {c : ℝ → Euc (m + 1)} {t : ℝ} (hc : DifferentiableAt ℝ c t) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun s => (⟨c s⟩ : WarpedSpace W)) t 1 :
      Euc (m + 1)) = deriv c t := by
  let mkW : Euc (m + 1) → WarpedSpace W := fun y => ⟨y⟩
  have h1 : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) mkW (c t) :=
    (wSm_mk W).contMDiffAt.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (m + 1)) c t :=
    mdifferentiableAt_iff_differentiableAt.mpr hc
  have hcomp := mfderiv_comp t h1 h2
  change ((mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (mkW ∘ c) t) 1 : Euc (m + 1)) = deriv c t
  rw [hcomp, ContinuousLinearMap.comp_apply]
  have hmc : (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) c t 1 : EuclideanSpace ℝ (Fin (m + 1))) = deriv c t := by
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) c t) (1 : ℝ) = fderiv ℝ c t (1 : ℝ); rw [mfderiv_eq_fderiv]
    rfl
  exact (warped_mfderiv_mk_apply W (c t) _).trans hmc
lemma warped_riemannianEDist_ne_top (p q : WarpedSpace W) :
    riemannianEDist (𝓡 (m + 1)) p q ≠ ⊤ := by
  let c : ℝ → Euc (m + 1) := fun t => AffineMap.lineMap p.coords q.coords t
  let γ : ℝ → WarpedSpace W := fun t => ⟨c t⟩
  have hc_smooth : ContDiff ℝ ∞ c :=
    (ContinuousAffineMap.lineMap (R := ℝ) p.coords q.coords).contDiff
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1 γ (Icc 0 1) :=
    ((wSm_mk W).comp hc_smooth.contMDiff).contMDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
  have hle : riemannianEDist (𝓡 (m + 1)) p q ≤ pathELength (𝓡 (m + 1)) γ 0 1 :=
    riemannianEDist_le_pathELength hγ_smooth (by simp [γ, c]) (by simp [γ, c]) zero_le_one
  refine ne_top_of_le_ne_top ?_ hle
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  let spd : ℝ → ℝ := fun t => ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1‖
  have hspd_cont : Continuous spd := by
    have hfun : spd = fun t => sqrt ((deriv c t).ofLp 0 ^ 2 +
          ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) * (deriv c t).ofLp i.succ ^ 2) := by
      ext t; dsimp only [spd]
      rw [wNorm, wMfd_one W (hc_smooth.differentiable (by simp) t)]
    rw [hfun]
    have hc1 : ContDiff ℝ 1 c := hc_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
    have hdc : Continuous (deriv c) := hc1.continuous_deriv le_rfl
    have hc0 : Continuous (fun t => (c t).ofLp 0) :=
      (pCLM (m + 1) 0).continuous.comp hc_smooth.continuous
    refine continuous_sqrt.comp (Continuous.add ?_ (continuous_finsetSum _ fun i _ => ?_))
    · exact ((pCLM (m + 1) 0).continuous.comp hdc).pow 2
    · refine Continuous.mul ?_ (((pCLM (m + 1) i.succ).continuous.comp hdc).pow 2)
      exact continuous_exp.comp (continuous_const.mul ((W.smooth i).continuous.comp hc0))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hspd_cont.continuousOn
  have hbd : ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1‖ₑ ≤
      ∫⁻ _t in Icc (0 : ℝ) 1, ofReal (max B 0) := by
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    rw [← ofReal_norm]
    refine ofReal_le_ofReal ?_
    have htB : ‖spd t‖ ≤ B := hB t ht
    rw [norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at htB; exact htB.trans (le_max_left B 0)
  refine ne_top_of_le_ne_top ?_ hbd
  simp

/-- Canonical Riemannian path-length `MetricSpace` instance on `WarpedSpace W`. -/
noncomputable instance instMetricSpaceWarpedSpace : MetricSpace (WarpedSpace W) :=
  (EMetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (WarpedSpace W)).toMetricSpace
    (warped_riemannianEDist_ne_top W)
instance instIsRiemannianManifoldWarpedSpace : IsRiemannianManifold (𝓡 (m + 1)) (WarpedSpace W) :=
  ⟨fun _ _ => rfl⟩
lemma wDist_int {p q : WarpedSpace W}
    {c : ℝ → EuclideanSpace ℝ (Fin (m + 1))} {a b : ℝ} (hab : a ≤ b)
    (hc : ContDiff ℝ 1 c) (ha : c a = p.coords) (hb : c b = q.coords) :
    dist p q ≤ ∫ t in Icc a b, sqrt ((deriv c t).ofLp 0 ^ 2 +
        ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) * (deriv c t).ofLp i.succ ^ 2) := by
  let γ : ℝ → WarpedSpace W := fun t => ⟨c t⟩
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1 γ (Icc a b) :=
    (((wSm_mk W).of_le (WithTop.coe_le_coe.mpr le_top)).comp hc.contMDiff).contMDiffOn
  have hed : edist p q ≤ pathELength (𝓡 (m + 1)) γ a b :=
    riemannianEDist_le_pathELength hγ (congrArg WarpedSpace.mk ha) (congrArg WarpedSpace.mk hb) hab
  let f : ℝ → ℝ := fun t => sqrt ((deriv c t).ofLp 0 ^ 2 +
      ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) * (deriv c t).ofLp i.succ ^ 2)
  have hf_nn : ∀ t, 0 ≤ f t := fun _ => sqrt_nonneg _
  have hf_cont : Continuous f := by
    have hdc : Continuous (deriv c) := hc.continuous_deriv le_rfl
    have hc0 : Continuous (fun t => (c t).ofLp 0) := (pCLM (m + 1) 0).continuous.comp hc.continuous
    refine continuous_sqrt.comp (Continuous.add ?_ (continuous_finsetSum _ fun i _ => ?_))
    · exact ((pCLM (m + 1) 0).continuous.comp hdc).pow 2
    · refine Continuous.mul ?_ (((pCLM (m + 1) i.succ).continuous.comp hdc).pow 2)
      exact continuous_exp.comp (continuous_const.mul ((W.smooth i).continuous.comp hc0))
  have hpath : pathELength (𝓡 (m + 1)) γ a b = ofReal (∫ t in Icc a b, f t) := by
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    have hlint : ∫⁻ t in Icc a b, ofReal (f t) = ofReal (∫ t in Icc a b, f t) :=
      (ofReal_integral_eq_lintegral_ofReal
        (hf_cont.continuousOn.integrableOn_compact isCompact_Icc)
        (Eventually.of_forall hf_nn)).symm
    rw [← hlint]
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    rw [← ofReal_norm, wNorm W (γ t)]
    have hv := wMfd_one W (hc.differentiable one_ne_zero t)
    exact congrArg (fun r => ofReal (sqrt r))
      (congrArg₂ (· + ·) (congrArg (fun z => z.ofLp 0 ^ 2) hv) (sum_congr rfl fun i _ =>
          congrArg (fun z => exp (-2 * W.w i ((c t).ofLp 0)) * z.ofLp i.succ ^ 2) hv))
  rw [dist_edist]
  calc (edist p q).toReal ≤ (ofReal (∫ t in Icc a b, f t)).toReal :=
        toReal_mono ENNReal.ofReal_ne_top (hed.trans_eq hpath)
    _ = ∫ t in Icc a b, f t :=
        toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun t _ => hf_nn t)

noncomputable def warpedVolume : Measure (WarpedSpace W) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).withDensity fun y =>
    ofReal (exp (-∑ i : Fin m, W.w i (y.ofLp 0)))).map
    (wChart W).symm


noncomputable def horoVec (τ : Fin m → ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cases 0 τ)
@[simp] lemma horoVec_zero (τ : Fin m → ℝ) : (horoVec τ).ofLp 0 = 0 := rfl
@[simp] lemma horoVec_succ (τ : Fin m → ℝ) (i : Fin m) : (horoVec τ).ofLp i.succ = τ i := rfl
lemma hV_0 : horoVec (0 : Fin m → ℝ) = 0 := PiLp.ext fun k => Fin.cases rfl (fun _ => rfl) k
lemma hV_add (τ₁ τ₂ : Fin m → ℝ) : horoVec (τ₁ + τ₂) = horoVec τ₁ + horoVec τ₂ :=
  PiLp.ext fun k => Fin.cases (zero_add (0 : ℝ)).symm (fun _ => rfl) k
lemma hV_neg (τ : Fin m → ℝ) : horoVec (-τ) = -horoVec τ :=
  PiLp.ext fun k => Fin.cases (neg_zero (G := ℝ)).symm (fun _ => rfl) k
lemma horoTr_inv (τ : Fin m → ℝ) (p : WarpedSpace W) :
    (⟨(⟨p.coords + horoVec τ⟩ : WarpedSpace W).coords + horoVec (-τ)⟩ : WarpedSpace W) = p := by
  cases p; simp [hV_neg]
lemma horoTr_rinv (τ : Fin m → ℝ) (p : WarpedSpace W) :
    (⟨(⟨p.coords + horoVec (-τ)⟩ : WarpedSpace W).coords + horoVec τ⟩ : WarpedSpace W) = p := by
  cases p; simp [hV_neg]
lemma horoTr_isom (τ : Fin m → ℝ) :
    Isometry (fun p : WarpedSpace W => (⟨p.coords + horoVec τ⟩ : WarpedSpace W)) := by
    have hnonexp : ∀ (σ : Fin m → ℝ) (p q : WarpedSpace W),
        dist (⟨p.coords + horoVec σ⟩ : WarpedSpace W) ⟨q.coords + horoVec σ⟩ ≤ dist p q := by
      intro σ p q
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have hlt : dist p q < dist p q + ε := lt_add_of_pos_right _ hε
      have hed : riemannianEDist (𝓡 (m + 1)) p q < ofReal (dist p q + ε) := by
        change edist p q < ofReal (dist p q + ε); rwa [edist_lt_ofReal]
      obtain ⟨γ, hγ0, hγ1, hγs, hlen, _, _⟩ :=
        exists_lt_locally_constant_of_riemannianEDist_lt hed (zero_lt_one' ℝ)
      let c : ℝ → Euc (m + 1) := fun t => (γ t).coords + horoVec σ
      have hc_orig : ContDiff ℝ 1 (fun t => (γ t).coords) := contMDiff_iff_contDiff.mp
          (((wSm_coords W).of_le (WithTop.coe_le_coe.mpr le_top)).comp hγs)
      have hc : ContDiff ℝ 1 c := hc_orig.add contDiff_const
      have h0 : c 0 = (⟨p.coords + horoVec σ⟩ : WarpedSpace W).coords := by simp [c, hγ0]
      have h1 : c 1 = (⟨q.coords + horoVec σ⟩ : WarpedSpace W).coords := by simp [c, hγ1]
      have hle := wDist_int W (zero_le_one' ℝ) hc h0 h1
      have hd_eq : ∀ t, deriv c t = deriv (fun s => (γ s).coords) t := fun t =>
        ((hc_orig.differentiable one_ne_zero t).hasDerivAt.add_const (horoVec σ)).deriv
      have hu_eq : ∀ t, (c t).ofLp 0 = (γ t).coords.ofLp 0 := fun t => by
        change (γ t).coords.ofLp 0 + (horoVec σ).ofLp 0 = _; simp
      let f : ℝ → ℝ := fun t => sqrt
        ((deriv c t).ofLp 0 ^ 2 + ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) *
          (deriv c t).ofLp i.succ ^ 2)
      have hf_nn : ∀ t, 0 ≤ f t := fun _ => sqrt_nonneg _
      have hf_cont : Continuous f := by
        have hdc := hc.continuous_deriv le_rfl
        have hc0 := (pCLM (m + 1) 0).continuous.comp hc.continuous
        refine continuous_sqrt.comp (Continuous.add ?_ (continuous_finsetSum _ fun i _ => ?_))
        · exact ((pCLM (m + 1) 0).continuous.comp hdc).pow 2
        · exact (continuous_exp.comp (continuous_const.mul ((W.smooth i).continuous.comp hc0))).mul
            (((pCLM (m + 1) i.succ).continuous.comp hdc).pow 2)
      have hpath : pathELength (𝓡 (m + 1)) γ 0 1 = ofReal (∫ t in Icc (0 : ℝ) 1, f t) := by
        rw [pathELength_eq_lintegral_mfderiv_Icc]
        have hlint : ∫⁻ t in Icc (0 : ℝ) 1, ofReal (f t) = ofReal (∫ t in Icc (0 : ℝ) 1, f t) :=
          (ofReal_integral_eq_lintegral_ofReal
            (hf_cont.continuousOn.integrableOn_compact isCompact_Icc)
            (Eventually.of_forall hf_nn)).symm
        rw [← hlint]
        refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        have hv : (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1 : EuclideanSpace ℝ (Fin (m + 1))) =
            deriv c t := by
          have h := wMfd_one W (hc_orig.differentiable one_ne_zero t)
          exact h.trans (hd_eq t).symm
        rw [← ofReal_norm, wNorm W (γ t)]
        exact congrArg (fun r => ofReal (sqrt r))
          (congrArg₂ (· + ·) (congrArg (fun z => z.ofLp 0 ^ 2) hv)
            (sum_congr rfl fun i _ => by rw [hv, hu_eq t]))
      rw [hpath] at hlen
      have hint_lt : ∫ t in Icc (0 : ℝ) 1, f t < dist p q + ε :=
        (ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos dist_nonneg hε)).mp hlen
      exact lt_of_le_of_lt hle hint_lt
    refine Isometry.of_dist_eq fun p q => le_antisymm (hnonexp τ p q) ?_
    have hrev := hnonexp (-τ) ⟨p.coords + horoVec τ⟩ ⟨q.coords + horoVec τ⟩
    simpa [hV_neg] using hrev

/-- Horospherical translation `(u, v) ↦ (u, v + τ)` as an isometry of `WarpedSpace W`. -/
noncomputable def horoTranslate (τ : Fin m → ℝ) : WarpedSpace W ≃ᵢ WarpedSpace W where
  toFun p := ⟨p.coords + horoVec τ⟩
  invFun p := ⟨p.coords + horoVec (-τ)⟩
  left_inv := horoTr_inv W τ
  right_inv := horoTr_rinv W τ
  isometry_toFun := horoTr_isom W τ
@[simp] lemma hTr_c (τ : Fin m → ℝ) (p : WarpedSpace W) :
    (horoTranslate W τ p).coords = p.coords + horoVec τ := by
  simp [horoTranslate]
@[simp] lemma hTr_0 (τ : Fin m → ℝ) (p : WarpedSpace W) :
    (horoTranslate W τ p).coords.ofLp 0 = p.coords.ofLp 0 := by
  simp [hTr_c]
@[simp] lemma hTr_s (τ : Fin m → ℝ) (p : WarpedSpace W) (i : Fin m) :
    (horoTranslate W τ p).coords.ofLp i.succ = p.coords.ofLp i.succ + τ i := by
  simp [hTr_c]
lemma horoLat_one : horoTranslate W (fun i : Fin m =>
    ((toAdd (1 : Multiplicative (Fin m → ℤ)) i : ℤ) : ℝ)) = 1 :=
  IsometryEquiv.ext fun p => by
    have hz : (fun i : Fin m => ((toAdd (1 : Multiplicative (Fin m → ℤ)) i : ℤ) : ℝ)) = 0 :=
      funext fun _ => Int.cast_zero
    rcases p with ⟨c⟩
    exact congrArg WarpedSpace.mk (by change c + horoVec _ = c; rw [hz, hV_0, add_zero])
lemma horoLat_mul (z₁ z₂ : Multiplicative (Fin m → ℤ)) :
    horoTranslate W (fun i => ((toAdd (z₁ * z₂) i : ℤ) : ℝ)) =
      horoTranslate W (fun i => ((toAdd z₁ i : ℤ) : ℝ)) *
        horoTranslate W (fun i => ((toAdd z₂ i : ℤ) : ℝ)) :=
  IsometryEquiv.ext fun p => by
    have ha : (fun i : Fin m => ((toAdd (z₁ * z₂) i : ℤ) : ℝ)) =
        (fun i => ((toAdd z₁ i : ℤ) : ℝ)) +
          (fun i => ((toAdd z₂ i : ℤ) : ℝ)) := by ext i; simp [toAdd_mul]
    have hc : (horoTranslate W (fun i => ((toAdd (z₁ * z₂) i : ℤ) : ℝ)) p).coords =
        (horoTranslate W (fun i => ((toAdd z₁ i : ℤ) : ℝ))
          (horoTranslate W (fun i => ((toAdd z₂ i : ℤ) : ℝ)) p)).coords := by
      rw [hTr_c, hTr_c, hTr_c, ha, hV_add, add_comm (horoVec _)]
      exact (add_assoc _ _ _).symm
    exact congrArg WarpedSpace.mk hc
/-- Horospherical `ℤ^m` lattice homomorphism into `Isom(WarpedSpace W)`. -/
noncomputable def hLatHom : Multiplicative (Fin m → ℤ) →* (WarpedSpace W ≃ᵢ WarpedSpace W) where
  toFun z := horoTranslate W (fun i => ((toAdd z i : ℤ) : ℝ))
  map_one' := horoLat_one W
  map_mul' := horoLat_mul W
@[simp] lemma hLat_0 (z : Multiplicative (Fin m → ℤ)) (p : WarpedSpace W) :
    (hLatHom W z p).coords.ofLp 0 = p.coords.ofLp 0 := by
  simp [hLatHom]
@[simp] lemma hLat_s (z : Multiplicative (Fin m → ℤ)) (p : WarpedSpace W) (i : Fin m) :
    (hLatHom W z p).coords.ofLp i.succ = p.coords.ofLp i.succ + ((toAdd z i : ℤ) : ℝ) := by
  simp [hLatHom]

/-- Full horospherical lattice subgroup `Γ ≅ ℤ^m` of `Isom(WarpedSpace W)`. -/
noncomputable def warpedLatticeSubgroup : Subgroup (WarpedSpace W ≃ᵢ WarpedSpace W) :=
  (hLatHom W).range

end WarpedManifold

/-- Isotropic warping data `w_i = ψ` (`i : Fin m`) on `ℝ × ℝ^m`. -/
def isotropicWarping (m : ℕ) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) : WarpingData m where
  w _ := ψ
  smooth _ := hψ


def hypW (m : ℕ) : WarpingData m where
  w _ := id
  smooth _ := contDiff_id

/-- Real hyperbolic `(m + 1)`-space `H^{m + 1} = WarpedSpace (hypW m)`. -/
abbrev HyperbolicSpace (m : ℕ) : Type := WarpedSpace (hypW m)

/-- The canonical Riemannian volume measure `e^{-m u} du dv` on `HyperbolicSpace m`. -/
noncomputable abbrev hyperbolicVolume (m : ℕ) : Measure (HyperbolicSpace m) :=
  warpedVolume (hypW m)


noncomputable def hypY {m : ℕ} (p : HyperbolicSpace m) : ℝ := exp (p.coords.ofLp 0)

/-- Upper-half-space horizontal coordinate `v(p) ∈ ℝ^m` on `HyperbolicSpace m`. -/
noncomputable def hypV {m : ℕ} (p : HyperbolicSpace m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => p.coords.ofLp i.succ)

/-- Inverse hyperbolic cosine `arccosh(x) = log(x + √(x^2 - 1))` on `[1, ∞)`. -/
noncomputable def hAcosh (x : ℝ) : ℝ := log (x + sqrt (x ^ 2 - 1))

/-- Hyperbolic cosine invariant `1 + ((y_p - y_q)^2 + ‖v_p - v_q‖^2) / (2 y_p y_q) ≥ 1`. -/
noncomputable def hypCosh {m : ℕ} (p q : HyperbolicSpace m) : ℝ :=
  1 + ((hypY p - hypY q) ^ 2 + ‖hypV p - hypV q‖ ^ 2) / (2 * hypY p * hypY q)

/-! ### Challenge theorem statements -/

/-- Universal cocompact positive theorem. -/
theorem cocompact_orbitalVolume_quasiDecreasing {M : Type*} [MetricSpace M] [ProperSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} (hμ : HasHomogeneousBalls μ)
    {Γ : Subgroup (M ≃ᵢ M)} (hΓ : IsDiscreteIsometrySubgroup Γ)
    (hcoc : IsCocompactIsometrySubgroup Γ) (x : M) {K : ℝ} (hK : 0 < K)
    (hstep : ∀ ρ : ℝ, 1 ≤ ρ → ballVolume μ x (ρ + 1 / 4) ≤ K * ballVolume μ x ρ) :
    IsOrbitalVolumeQuasiDecreasing μ Γ x := by
  sorry

/-- Euclidean Cartan-Hadamard theorem. -/
theorem euclidean_isCartanHadamardManifold (n : ℕ) :
    IsCartanHadamardManifold n (EuclideanSpace ℝ (Fin n)) ∧
      HasConstantSectionalCurvature n (EuclideanSpace ℝ (Fin n)) 0 ∧
      IsRiemannianVolume n (EuclideanSpace ℝ (Fin n)) volume := by
  sorry

/-- Universal Euclidean positive theorem. -/
theorem euclidean_orbitalVolume_quasiDecreasing {n : ℕ} (hn : 1 ≤ n)
    {Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))}
    (hΓ : IsDiscreteIsometrySubgroup Γ) (x : EuclideanSpace ℝ (Fin n)) :
    (∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₁ ≤ ρ₂ →
      orbitalVolumeRatio (volume : Measure (EuclideanSpace ℝ (Fin n))) Γ x ρ₂ ≤ (5 : ℝ) ^ n *
          orbitalVolumeRatio (volume : Measure (EuclideanSpace ℝ (Fin n))) Γ x ρ₁) ∧
      IsOrbitalVolumeQuasiDecreasing (volume : Measure (EuclideanSpace ℝ (Fin n))) Γ x := by
  sorry

/-- Positive `1/4`-pinching theorem for horospherical lattices (`n = m + 1 ≥ 2`). -/
theorem orbitalVolume_quasiDecreasing_of_quarterPinched {m : ℕ} (hm : 0 < m)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {b a : ℝ}
    (hb : 0 < b) (hba : a ≤ 2 * b)
    (hlo : ∀ u : ℝ, b ≤ deriv ψ u) (hhi : ∀ u : ℝ, deriv ψ u ≤ a)
    (x : WarpedSpace (isotropicWarping m ψ hψ)) :
    IsOrbitalVolumeQuasiDecreasing (warpedVolume (isotropicWarping m ψ hψ))
      (warpedLatticeSubgroup (isotropicWarping m ψ hψ)) x := by
  sorry

/-- Sharp super-`1/4`-pinched finitely generated counterexample (`κ > 4`, all `n ≥ 2`). -/
theorem superQuarterPinched_fg_counterexample (n : ℕ) (hn : 2 ≤ n) (κ : ℝ) (hκ : 4 < κ) :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (_ : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsRiemannianManifold (𝓡 n) M)
      (_ : MeasurableSpace M) (_ : BorelSpace M)
      (μ : Measure M) (Γ : Subgroup (M ≃ᵢ M)),
      IsCartanHadamardManifold n M ∧
      HasPinchedSectionalCurvature n M (-κ) (-1) ∧
      IsRiemannianVolume n M μ ∧
      IsDiscreteIsometrySubgroup Γ ∧
      Group.FG Γ ∧
      Nonempty (Γ ≃* Multiplicative (Fin (n - 1) → ℤ)) ∧
      ∀ x : M, Filter.liminf (orbitalVolumeRatio μ Γ x) atTop = 0 ∧
        IsBoundedUnder (· ≤ ·) atTop (orbitalVolumeRatio μ Γ x) ∧
        0 < Filter.limsup (orbitalVolumeRatio μ Γ x) atTop ∧
        ¬ IsOrbitalVolumeQuasiDecreasing μ Γ x ∧
        ¬ IsAsymptoticallyDecreasing (orbitalVolumeRatio μ Γ x) := by
  sorry

/-- Infinite cyclic finitely generated counterexample in every dimension `n ≥ 2`. -/
theorem cyclic_pinchedHadamard_counterexample (n : ℕ) (hn : 2 ≤ n) :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (_ : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsRiemannianManifold (𝓡 n) M)
      (_ : MeasurableSpace M) (_ : BorelSpace M)
      (μ : Measure M) (Γ : Subgroup (M ≃ᵢ M)) (κ : ℝ),
      1 < κ ∧
      IsCartanHadamardManifold n M ∧
      HasPinchedSectionalCurvature n M (-κ) (-1) ∧
      IsRiemannianVolume n M μ ∧
      IsDiscreteIsometrySubgroup Γ ∧
      Group.FG Γ ∧
      Nonempty (Γ ≃* Multiplicative ℤ) ∧
      ∀ x : M, ¬ IsOrbitalVolumeQuasiDecreasing μ Γ x ∧
        ¬ IsAsymptoticallyDecreasing (orbitalVolumeRatio μ Γ x) := by
  sorry

/-- Negative resolution of MathOverflow #291593 (`user50806`) on Cartan-Hadamard manifolds. -/
theorem mathoverflow_291593 : ¬ (∀ (n : ℕ), 1 ≤ n →
      ∀ (M : Type) [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
        [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (TangentSpace (𝓡 n) : M → Type _)]
        [IsRiemannianManifold (𝓡 n) M]
        [MeasurableSpace M] [BorelSpace M],
        IsCartanHadamardManifold n M →
        ∀ (μ : Measure M), IsRiemannianVolume n M μ →
        ∀ (Γ : Subgroup (M ≃ᵢ M)), IsDiscreteIsometrySubgroup Γ → Group.FG Γ →
        ∀ x : M, IsOrbitalVolumeQuasiDecreasing μ Γ x) := by
  sorry

/-- Real hyperbolic space `H^{m + 1}` is a smooth Cartan-Hadamard manifold of constant sectional
curvature `-1`. -/
theorem hyperbolic_isCartanHadamardManifold (m : ℕ) :
    IsCartanHadamardManifold (m + 1) (HyperbolicSpace m) ∧
      HasConstantSectionalCurvature (m + 1) (HyperbolicSpace m) (-1) ∧
      IsRiemannianVolume (m + 1) (HyperbolicSpace m) (hyperbolicVolume m) := by
  sorry

/-- Exact Riemannian distance formula `arcosh (1 + ‖p - q‖² / (2 y(p) y(q)))` on `H^{m + 1}`. -/
theorem hyperbolic_dist_eq {m : ℕ} (p q : HyperbolicSpace m) :
    dist p q = hAcosh (hypCosh p q) := by
  sorry

/-- Sharp two-sided exponential ball-volume bounds `≍ exp (m * ρ)` on `HyperbolicSpace m`. -/
theorem hyperbolic_ballVolume_bounds {m : ℕ} (hm : 0 < m) :
    ∃ cV CV : ℝ, 0 < cV ∧ cV ≤ CV ∧ ∀ (x : HyperbolicSpace m) {ρ : ℝ}, 1 ≤ ρ →
      cV * exp ((m : ℝ) * ρ) ≤ ballVolume (hyperbolicVolume m) x ρ ∧
      ballVolume (hyperbolicVolume m) x ρ ≤ CV * exp ((m : ℝ) * ρ) := by
  sorry

/-- Positive hyperbolic theorem 1 (pure-exponential / convex-cocompact groups on `H^{m + 1}`). -/
theorem hyperbolic_pureExponential_quasiDecreasing {m : ℕ} (hm : 0 < m)
    {Γ : Subgroup (HyperbolicSpace m ≃ᵢ HyperbolicSpace m)}
    (hΓ : IsDiscreteIsometrySubgroup Γ) (x : HyperbolicSpace m)
    {δ ρ₀ c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN : ∀ ρ : ℝ, ρ₀ ≤ ρ → c₁ * exp (δ * ρ) ≤ (orbitalCount Γ x ρ : ℝ) ∧
      (orbitalCount Γ x ρ : ℝ) ≤ c₂ * exp (δ * ρ)) :
    δ ≤ (m : ℝ) ∧ IsOrbitalVolumeQuasiDecreasing (hyperbolicVolume m) Γ x := by
  sorry

/-- Positive hyperbolic theorem 2 (standard rank-`r` parabolic subgroups `ℤ^r` on `H^{m + 1}`). -/
theorem hyperbolic_parabolic_quasiDecreasing {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    ∃ Γ : Subgroup (HyperbolicSpace m ≃ᵢ HyperbolicSpace m), IsDiscreteIsometrySubgroup Γ ∧
      Group.FG Γ ∧
      Nonempty (Γ ≃* Multiplicative (Fin r → ℤ)) ∧
      ∀ x : HyperbolicSpace m, IsOrbitalVolumeQuasiDecreasing (hyperbolicVolume m) Γ x := by
  sorry

/-- Multi-scale free Schottky counterexample on real hyperbolic space `H^{m + 1}` (`K ≡ -1`). -/
theorem hyperbolic_schottky_counterexample {m : ℕ} (hm : 0 < m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδm : δ ≤ (m : ℝ) / 2) :
    ∃ (ι : Type) (Γ : Subgroup (HyperbolicSpace m ≃ᵢ HyperbolicSpace m)), Infinite ι ∧
      IsDiscreteIsometrySubgroup Γ ∧
      Nonempty (Γ ≃* FreeGroup ι) ∧
      ∀ x : HyperbolicSpace m, criticalExponent Γ x = δ ∧ (∃ Δ : ℝ, 0 < Δ ∧ ∀ R C : ℝ, 0 < C →
          ∃ ρ : ℝ, R ≤ ρ ∧ C * orbitalVolumeRatio (hyperbolicVolume m) Γ x ρ <
              orbitalVolumeRatio (hyperbolicVolume m) Γ x (ρ + Δ)) ∧
        ¬ IsOrbitalVolumeQuasiDecreasing (hyperbolicVolume m) Γ x ∧
        ¬ IsAsymptoticallyDecreasing (orbitalVolumeRatio (hyperbolicVolume m) Γ x) := by
  sorry

end Mathoverflow291593

end
