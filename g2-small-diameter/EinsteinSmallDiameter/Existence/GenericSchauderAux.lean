import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled
import TauCeti.Analysis.PDE.Regularity.Classical

/-!
# Auxiliary lemmas for the componentwise interior Schauder estimate

Bridge lemmas between classical `C¹` data on `ℝ⁷` and the scalar weak
divergence-form Schauder estimate of Tau Ceti
(`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le`).
The main one is `SchauderAux.scalar_bridge`: the scalar estimate for a `C¹` function `v` on a
neighbourhood of `closedBall x₀ (2r)`, with the weak equation stated for classical test functions.
-/

open MeasureTheory Metric Filter Set TopologicalSpace TauCeti TauCeti.PDE TauCeti.MeasureTheory
open scoped NNReal ENNReal Topology Distributions Gradient InnerProductSpace Matrix

namespace EinsteinSmallDiameter
namespace Existence
namespace SchauderAux

local notation "R7" => EuclideanSpace ℝ (Fin 7)

/-- Real-valued form of a Hölder bound: `dist (f x) (f y) ≤ C * dist x y ^ r` on `s`. -/
theorem holderOnWith_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X} (h : HolderOnWith C r f s) {x y : X} (hx : x ∈ s)
    (hy : y ∈ s) : dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ) := by
  have := h x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)] at this
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this

/-- Converse of `holderOnWith_dist_le`: a bound on distances gives `HolderOnWith`. -/
theorem holderOnWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) : HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- The operator norm of the difference of two matrix bilinear forms is at most the sum of the absolute values of the entries of the difference of the matrices. -/
theorem norm_matrixBilinearForm_sub_le (A B : Matrix (Fin 7) (Fin 7) ℝ) :
    ‖matrixBilinearForm A - matrixBilinearForm B‖ ≤ ∑ i, ∑ j, |A i j - B i j| := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun η ξ => ?_
  have h : (matrixBilinearForm A - matrixBilinearForm B) η ξ =
      ∑ i, ∑ j, (A i j - B i j) * η i * ξ j := by
    simp only [sub_apply, matrixBilinearForm_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h, Real.norm_eq_abs]
  calc |∑ i, ∑ j, (A i j - B i j) * η i * ξ j|
      ≤ ∑ i, ∑ j, |(A i j - B i j) * η i * ξ j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |A i j - B i j| * ‖η‖ * ‖ξ‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        gcongr
        · exact (PiLp.norm_apply_le η i)
        · exact (PiLp.norm_apply_le ξ j)
    _ = (∑ i, ∑ j, |A i j - B i j|) * ‖η‖ * ‖ξ‖ := by
        simp only [← Finset.sum_mul]

/-- The `i`-th coordinate of the gradient of `φ` at `x` is the derivative of `φ` in direction `eᵢ`. -/
theorem gradient_apply_coord (φ : R7 → ℝ) (x : R7) (i : Fin 7) :
    (∇ φ x) i = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  have h : ⟪∇ φ x, EuclideanSpace.single i 1⟫_ℝ = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    rw [gradient]; exact InnerProductSpace.toDual_symm_apply
  rw [EuclideanSpace.inner_single_right] at h
  simpa using h

/-- For a linear map `T : ℝ⁷ → F` into an inner product space with orthonormal basis `e`, `‖T‖` is at most the sum of the norms of the gradients of the components `⟪e c, T ·⟫` (reassembly step). -/
theorem norm_le_sum_grad {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ F) (T : R7 →L[ℝ] F) :
    ‖T‖ ≤ ∑ c, ‖(InnerProductSpace.toDual ℝ R7).symm ((innerSL ℝ (e c)).comp T)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h1 : ‖T w‖ ≤ ∑ c, |⟪e c, T w⟫_ℝ| := by
    conv_lhs => rw [← e.sum_repr' (T w)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [norm_smul, e.orthonormal.1 c, mul_one, Real.norm_eq_abs]
  have h2 : ∀ c, |⟪e c, T w⟫_ℝ| ≤
      ‖(InnerProductSpace.toDual ℝ R7).symm ((innerSL ℝ (e c)).comp T)‖ * ‖w‖ := fun c => by
    have : ⟪e c, T w⟫_ℝ = ⟪(InnerProductSpace.toDual ℝ R7).symm ((innerSL ℝ (e c)).comp T), w⟫_ℝ := by
      rw [InnerProductSpace.toDual_symm_apply]; simp
    rw [this]
    exact abs_real_inner_le_norm _ _
  calc ‖T w‖ ≤ ∑ c, |⟪e c, T w⟫_ℝ| := h1
    _ ≤ ∑ c, ‖(InnerProductSpace.toDual ℝ R7).symm ((innerSL ℝ (e c)).comp T)‖ * ‖w‖ :=
        Finset.sum_le_sum fun c _ => h2 c
    _ = _ := by rw [Finset.sum_mul]

/-- Pointwise identity: the vector weak-form integrand `Σ a_ij ⟪∂_j u, ∂_i (φ • e)⟫` equals the scalar integrand `a(∇φ, ∇⟪e, u⟫)` for the component `⟪e, u⟫`. -/
theorem pointwise_component {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : F) (a : Matrix (Fin 7) (Fin 7) ℝ) (u : R7 → F) (φ : R7 → ℝ)
    (x : R7) (hu : DifferentiableAt ℝ u x) (hφ : DifferentiableAt ℝ φ x) :
    (∑ i, ∑ j, a i j * ⟪fderiv ℝ u x (EuclideanSpace.single j 1),
        fderiv ℝ (fun y => φ y • e) x (EuclideanSpace.single i 1)⟫_ℝ) =
      matrixBilinearForm a (∇ φ x) (∇ (fun y => ⟪e, u y⟫_ℝ) x) := by
  have h1 : fderiv ℝ (fun y => φ y • e) x = (fderiv ℝ φ x).smulRight e := fderiv_smul_const hφ e
  have h2 : fderiv ℝ (fun y => ⟪e, u y⟫_ℝ) x = (innerSL ℝ e).comp (fderiv ℝ u x) :=
    ((innerSL ℝ e).hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  rw [matrixBilinearForm_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1, gradient_apply_coord, gradient_apply_coord, h2]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    inner_smul_right]
  rw [real_inner_comm]
  ring

/-- Pointwise identity: the right-hand side `Σ ⟪G_i, ∂_i (φ • e)⟫ + ⟪f, φ • e⟫` of the vector weak form equals the scalar one for the components `⟪e, G_i⟫`, `⟪e, f⟫`. -/
theorem pointwise_component_rhs {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : F) (G : Fin 7 → F) (f : F) (φ : R7 → ℝ) (x : R7) (hφ : DifferentiableAt ℝ φ x) :
    (∑ i, ⟪G i, fderiv ℝ (fun y => φ y • e) x (EuclideanSpace.single i 1)⟫_ℝ) +
        ⟪f, φ x • e⟫_ℝ =
      ⟪(WithLp.toLp 2 fun i => ⟪e, G i⟫_ℝ : R7), ∇ φ x⟫_ℝ + ⟪e, f⟫_ℝ * φ x := by
  have h1 : fderiv ℝ (fun y => φ y • e) x = (fderiv ℝ φ x).smulRight e := fderiv_smul_const hφ e
  rw [PiLp.inner_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, gradient_apply_coord]
    simp only [ContinuousLinearMap.smulRight_apply, inner_smul_right]
    rw [real_inner_comm]
    simp [mul_comm]
  · rw [inner_smul_right, real_inner_comm]; ring

/-- The Euclidean norm on `ℝ⁷` is at most the sum of the absolute values of the coordinates. -/
theorem norm_euclid_le_sum_abs (v : R7) : ‖v‖ ≤ ∑ i, |v i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  simpa using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |v i|)
    (fun i _ => abs_nonneg _)

/-- `η ⬝ᵥ (A *ᵥ ξ) = Σ_ij A_ij η_i ξ_j`. -/
theorem dotProduct_mulVec_eq_sum (A : Matrix (Fin 7) (Fin 7) ℝ) (η ξ : R7) :
    η ⬝ᵥ (A *ᵥ ξ) = ∑ i, ∑ j, A i j * η i * ξ j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Coordinate form of ellipticity (lower bound for the quadratic form, bound `Lam` for the bilinear form) gives Tau Ceti's `UniformlyEllipticOn`. -/
theorem uniformlyEllipticOn_of_coord {a : R7 → Matrix (Fin 7) (Fin 7) ℝ} {x₀ : R7} {R lam Lam : ℝ}
    (hR : 0 < R) (hlam : 0 < lam)
    (hell : ∀ x ∈ ball x₀ R, (∀ ξ : Fin 7 → ℝ, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) ∧
      ∀ η ξ : R7, |∑ i, ∑ j, a x i j * η i * ξ j| ≤ Lam * ‖η‖ * ‖ξ‖) :
    UniformlyEllipticOn (ball x₀ R) a lam Lam := by
  have hq : ∀ x ∈ ball x₀ R, ∀ ξ : R7, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ) := by
    intro x hx ξ
    have h := (hell x hx).1 (fun i => ξ i)
    rw [EuclideanSpace.norm_sq_eq, dotProduct_mulVec_eq_sum]
    simpa only [Real.norm_eq_abs, sq_abs] using h
  refine ⟨hlam, ?_, fun {x} hx => ⟨fun ξ => ?_, fun η ξ => ?_⟩⟩
  · have h1 := hq x₀ (mem_ball_self hR) (EuclideanSpace.single 0 1)
    have h2 := (hell x₀ (mem_ball_self hR)).2 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    rw [← dotProduct_mulVec_eq_sum] at h2
    have h3 := h1.trans (le_abs_self _) |>.trans h2
    simpa using h3
  · simpa [Matrix.toQuadraticForm'_apply] using hq x hx ξ
  · rw [dotProduct_mulVec_eq_sum]; exact (hell x hx).2 η ξ

/-- A function continuous on a compact set and zero outside it is integrable. -/
theorem integrable_of_cont_of_zero {K : Set R7} (hK : IsCompact K) {F : R7 → ℝ}
    (hF : ContinuousOn F K) (hz : ∀ x ∉ K, F x = 0) : Integrable F (volume : Measure R7) := by
  have := hF.integrableOn_compact (μ := (volume : Measure R7)) hK
  exact (integrableOn_iff_integrable_of_support_subset (s := K)
    (fun x hx => by by_contra h; exact hx (hz x h))).1 this

/-- **Scalar interior Schauder estimate for classical `C¹` data (bridge to Tau Ceti).** For a `C¹` function `v` near `closedBall x₀ (2r)`, scalar coefficients `a` (elliptic, Hölder), `G` Hölder, `f` bounded continuous, solving the weak equation against classical smooth compactly supported test functions on `B(x₀, 2r)`, the classical gradient `∇v` is `α`-Hölder on `B(x₀, r)` with constant `C (Mv r^{-1-α} + KG + Mf r^{1-α})` and `|∇v| ≤ C (Mv/r + KG r^α + Mf r)`, with `C` independent of `r`. Obtained from `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le` (`n = 6`, `β = α`, `q = ∞`) with `Ω = B(x₀, 2r)`, the Sobolev representative from `W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact`, and `eqOn_preciseRepresentative_of_continuousOn`. -/
theorem scalar_bridge {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam M : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : R7 → Matrix (Fin 7) (Fin 7) ℝ} {G : R7 → R7} {f : R7 → ℝ}
      {v : R7 → ℝ} {x₀ : R7} {r ρ' : ℝ} {Ka KG Mf Mv : ℝ≥0},
      0 < r → 2 * r < ρ' → ContDiffOn ℝ 1 v (ball x₀ ρ') →
      UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball x₀ (2 * r)) →
      (Ka : ℝ) * r ^ (α : ℝ) ≤ M →
      HolderOnWith KG α G (ball x₀ (2 * r)) →
      ContinuousOn f (ball x₀ (2 * r)) → (∀ x ∈ ball x₀ (2 * r), ‖f x‖ ≤ Mf) →
      (∀ x ∈ ball x₀ (2 * r), ‖v x‖ ≤ Mv) →
      (∀ φ : 𝓓((⟨ball x₀ (2 * r), isOpen_ball⟩ : Opens R7), ℝ),
        ∫ x, matrixBilinearForm (a x) (∇ (φ : R7 → ℝ) x) (∇ v x) =
          ∫ x, (⟪G x, ∇ (φ : R7 → ℝ) x⟫_ℝ + f x * φ x)) →
      HolderOnWith (C * (Mv * r ^ (-(1 + (α : ℝ))) + KG + Mf * r ^ (1 - (α : ℝ)))).toNNReal α
          (fun x => ∇ v x) (ball x₀ r) ∧
        ∀ x ∈ ball x₀ r, ‖∇ v x‖ ≤ C * (Mv / r + KG * r ^ (α : ℝ) + (Mf : ℝ) * r) := by
  obtain ⟨C, hC, H⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le (n := 6)
      (α := α) (β := α) hα hα1 le_rfl (q := ⊤) le_top (by simpa using hα1.le)
      (lam := lam) (Lam := Lam) (M := M)
  refine ⟨C, hC, ?_⟩
  intro a G f v x₀ r ρ' Ka KG Mf Mv hr hρ hv hell hKa hM hG hf hfb hvb hweak
  let Om : Opens R7 := ⟨ball x₀ (2 * r), isOpen_ball⟩
  obtain ⟨U, hU1, hU2⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (p := 2) (Omega := Om) (isOpen_ball (x := x₀) (ε := ρ')) hv
    (isCompact_closedBall x₀ (2 * r)) ball_subset_closedBall
    ((closedBall_subset_ball hρ))
  have hfm : MemLp f ⊤ (volume.restrict (ball x₀ (2 * r))) :=
    memLp_top_of_bound (hf.aestronglyMeasurable measurableSet_ball) Mf
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ hfb))
  have hfn : (eLpNorm f ⊤ (volume.restrict (ball x₀ (2 * r)))).toReal ≤ Mf := by
    rw [eLpNorm_exponent_top hfm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal Mf.2 (eLpNormEssSup_le_of_ae_bound
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ hfb)))
  have hvm : ∀ᵐ x ∂volume.restrict (ball x₀ (2 * r)), |(W1p.value U : R7 → ℝ) x| ≤ Mv := by
    filter_upwards [hU1, ae_restrict_mem (measurableSet_ball (x := x₀) (ε := 2 * r))] with x hx hxm
    rw [hx]; simpa using hvb x hxm
  have hweak' : ∀ φ : 𝓓(Om, ℝ), energyFormH1 a 0 0 U (W1p.ofTestFunctionₗ volume Om 2 φ) =
      (∫ x in Om, ⟪G x, ∇ (φ : R7 → ℝ) x⟫_ℝ) + ∫ x in Om, f x * φ x := by
    intro φ
    have hφs : tsupport (φ : R7 → ℝ) ⊆ ball x₀ (2 * r) := φ.tsupport_subset
    have hφc : IsCompact (tsupport (φ : R7 → ℝ)) := φ.hasCompactSupport
    have hgz : ∀ x ∉ tsupport (φ : R7 → ℝ), ∇ (φ : R7 → ℝ) x = 0 := fun x hx => by
      simp [gradient, fderiv_of_notMem_tsupport ℝ hx]
    have hφz : ∀ x ∉ tsupport (φ : R7 → ℝ), (φ : R7 → ℝ) x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport hx
    have hgc : Continuous (∇ (φ : R7 → ℝ)) := by
      have h1 : ContDiff ℝ 1 (φ : R7 → ℝ) := φ.contDiff.of_le (by simp)
      exact (InnerProductSpace.toDual ℝ R7).symm.continuous.comp (h1.continuous_fderiv one_ne_zero)
    have hGc : ContinuousOn G (ball x₀ (2 * r)) := hG.continuousOn hα
    have i1 : Integrable (fun x => ⟪G x, ∇ (φ : R7 → ℝ) x⟫_ℝ) :=
      integrable_of_cont_of_zero hφc
        (((hGc.mono hφs).inner hgc.continuousOn))
        (fun x hx => by simp [hgz x hx])
    have i2 : Integrable (fun x => f x * (φ : R7 → ℝ) x) :=
      integrable_of_cont_of_zero hφc
        ((hf.mono hφs).mul φ.continuous.continuousOn)
        (fun x hx => by simp [hφz x hx])
    have hL : energyFormH1 a 0 0 U (W1p.ofTestFunctionₗ volume Om 2 φ) =
        ∫ x, matrixBilinearForm (a x) (∇ (φ : R7 → ℝ) x) (∇ v x) := by
      rw [energyFormH1_def]
      have : ∫ x in (Om : Set R7), energyIntegrand (a x) ((0 : R7 → R7) x) ((0 : R7 → ℝ) x) (jetField U x)
          (jetField (W1p.ofTestFunctionₗ volume Om 2 φ) x) ∂volume =
          ∫ x in (Om : Set R7), matrixBilinearForm (a x) (∇ (φ : R7 → ℝ) x) (∇ v x) := by
        refine integral_congr_ae ?_
        filter_upwards [jetField_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ, hU1, hU2] with
          x hx h1 h2
        rw [hx, jetField_apply, h1, h2]
        simp [energyIntegrand_apply, driftForm_apply, massForm_apply]
      rw [this]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [hgz x (fun h => hx (hφs h))]
    rw [hL, hweak φ, integral_add i1 i2]
    congr 1
    · exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [hgz x (fun h => hx (hφs h))]).symm
    · exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [hφz x (fun h => hx (hφs h))]).symm
  obtain ⟨h1, h2⟩ := H (Omega := Om) (u := U) hell hKa hG hM hfm hweak' hvm hr subset_rfl
  have hr0 : (0 : ℝ) ≤ r := hr.le
  have heq : EqOn (preciseRepresentative volume (W1p.gradient U : R7 → R7)) (∇ v)
      (ball x₀ (2 * r)) :=
    eqOn_preciseRepresentative_of_continuousOn isOpen_ball
      (W1p.locallyIntegrableOn_gradient U) hU2
      ((InnerProductSpace.toDual ℝ R7).symm.continuous.comp_continuousOn
        ((hv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono (ball_subset_ball hρ.le)))
  have hheq : ∀ x ∈ ball x₀ r, preciseRepresentative volume (W1p.gradient U : R7 → R7) x = ∇ v x :=
    fun x hx => heq (ball_subset_ball (by linarith) hx)
  have e1 : r ^ (-(1 + (α : ℝ))) * r ^ (1 + (α : ℝ)) = 1 := by
    rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  have e2 : r ^ (-(1 + (α : ℝ))) * r ^ (2 : ℝ) = r ^ (1 - (α : ℝ)) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have e3 : r * r ^ (α : ℝ) = r ^ (1 + (α : ℝ)) := by
    rw [Real.rpow_add hr, Real.rpow_one]
  have e4 : r * r = r ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
  have hTop : (2 : ℝ) - ((6 : ℕ) + 1 : ℝ) / (⊤ : ℝ≥0∞).toReal = 2 := by simp
  rw [hTop] at h1 h2
  have hP : 0 < r ^ (-(1 + (α : ℝ))) := Real.rpow_pos_of_pos hr _
  have hE := hfn
  have hr1a : 0 ≤ r ^ (1 - (α : ℝ)) := Real.rpow_nonneg hr0 _
  have hKGn : (0 : ℝ) ≤ KG := KG.2
  have hEn : 0 ≤ (eLpNorm f ⊤ (volume.restrict (ball x₀ (2 * r)))).toReal := ENNReal.toReal_nonneg
  have hmain : C * r ^ (-(1 + (α : ℝ))) * ((Mv : ℝ) + r ^ (2 : ℝ) *
      (eLpNorm f ⊤ (volume.restrict (ball x₀ (2 * r)))).toReal + r ^ (1 + (α : ℝ)) * KG) =
      C * ((Mv : ℝ) * r ^ (-(1 + (α : ℝ))) + r ^ (1 - (α : ℝ)) *
        (eLpNorm f ⊤ (volume.restrict (ball x₀ (2 * r)))).toReal + KG) := by
    rw [← e2]
    have := e1
    linear_combination (C * KG) * this
  refine ⟨?_, ?_⟩
  · have hle : C * r ^ (-(1 + (α : ℝ))) * ((Mv : ℝ) + r ^ (2 : ℝ) *
        (eLpNorm f ⊤ (volume.restrict (ball x₀ (2 * r)))).toReal + r ^ (1 + (α : ℝ)) * KG) ≤
        C * ((Mv : ℝ) * r ^ (-(1 + (α : ℝ))) + KG + (Mf : ℝ) * r ^ (1 - (α : ℝ))) := by
      rw [hmain]
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hE hr1a]) hC
    have hc := h1.mono_const (Real.toNNReal_le_toNNReal hle)
    intro x hx y hy
    show edist (∇ v x) (∇ v y) ≤ _
    rw [← hheq x hx, ← hheq y hy]
    exact hc x hx y hy
  · intro x hx
    have h2x := h2 x hx
    rw [hheq x hx] at h2x
    have h3 : r * ‖∇ v x‖ ≤ r * (C * ((Mv : ℝ) / r + KG * r ^ (α : ℝ) + (Mf : ℝ) * r)) := by
      refine h2x.trans ?_
      have : r * (C * ((Mv : ℝ) / r + KG * r ^ (α : ℝ) + (Mf : ℝ) * r)) =
          C * ((Mv : ℝ) + KG * (r * r ^ (α : ℝ)) + (Mf : ℝ) * (r * r)) := by
        field_simp
      rw [this, e3, e4]
      refine mul_le_mul_of_nonneg_left ?_ hC
      nlinarith [mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg hr0 2)]
    exact le_of_mul_le_mul_left h3 hr

/-- Cauchy–Schwarz for a symmetric nonnegative matrix: if `0 ≤ ξᵀ S ξ ≤ Lam |ξ|²` then `|ηᵀ S ξ| ≤ Lam |η| |ξ|`. -/
theorem abs_bilinear_le_of_symm_quadratic {S : Matrix (Fin 7) (Fin 7) ℝ}
    (hS : ∀ i j, S i j = S j i) {Lam : ℝ}
    (h0 : ∀ ξ : R7, 0 ≤ ∑ i, ∑ j, S i j * ξ i * ξ j)
    (h1 : ∀ ξ : R7, ∑ i, ∑ j, S i j * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2) (η ξ : R7) :
    |∑ i, ∑ j, S i j * η i * ξ j| ≤ Lam * ‖η‖ * ‖ξ‖ := by
  set B := matrixBilinearForm S with hB
  have hsum : ∀ η ξ : R7, ∑ i, ∑ j, S i j * η i * ξ j = B η ξ := fun η ξ => by
    rw [hB, matrixBilinearForm_apply, dotProduct_mulVec_eq_sum]
  have hsymm : ∀ η ξ : R7, B η ξ = B ξ η := fun η ξ => by
    have hT : Sᵀ = S := by ext i j; exact (hS j i)
    rw [hB, ← matrixBilinearForm_transpose_apply, hT]
  simp only [hsum] at h0 h1 ⊢
  have hLam : 0 ≤ Lam := by
    have := (h0 (EuclideanSpace.single 0 1)).trans (h1 (EuclideanSpace.single 0 1))
    simpa using this
  -- unit vectors
  have hunit : ∀ η ξ : R7, ‖η‖ = 1 → ‖ξ‖ = 1 → |B η ξ| ≤ Lam := by
    intro η ξ hη hξ
    have e1 : B (η + ξ) (η + ξ) = B η η + 2 * B η ξ + B ξ ξ := by
      simp only [map_add, add_apply]; linarith [hsymm ξ η]
    have e2 : B (η - ξ) (η - ξ) = B η η - 2 * B η ξ + B ξ ξ := by
      simp only [map_sub, sub_apply]; linarith [hsymm ξ η]
    have n1 : ‖η + ξ‖ ^ 2 ≤ 4 := by
      have := norm_add_le η ξ
      nlinarith [norm_nonneg (η + ξ)]
    have n2 : ‖η - ξ‖ ^ 2 ≤ 4 := by
      have := norm_sub_le η ξ
      nlinarith [norm_nonneg (η - ξ)]
    have a1 := h1 (η + ξ)
    have a2 := h1 (η - ξ)
    have b1 := h0 (η + ξ)
    have b2 := h0 (η - ξ)
    rw [abs_le]; constructor <;> nlinarith
  by_cases hη0 : η = 0
  · simp [hη0]
  by_cases hξ0 : ξ = 0
  · simp [hξ0]
  have hnη : 0 < ‖η‖ := norm_pos_iff.2 hη0
  have hnξ : 0 < ‖ξ‖ := norm_pos_iff.2 hξ0
  have := hunit (‖η‖⁻¹ • η) (‖ξ‖⁻¹ • ξ) (by rw [norm_smul]; simp [hnη.ne'])
    (by rw [norm_smul]; simp [hnξ.ne'])
  simp only [map_smul, smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.2 hnη), abs_of_pos (inv_pos.2 hnξ)] at this
  have h2 : |B η ξ| ≤ Lam * (‖η‖ * ‖ξ‖) := by
    have := mul_le_mul_of_nonneg_left this (mul_pos hnη hnξ).le
    calc |B η ξ| = ‖η‖ * ‖ξ‖ * (‖ξ‖⁻¹ * (‖η‖⁻¹ * |B η ξ|)) := by field_simp
      _ ≤ _ := by simpa [mul_comm] using this
  linarith

end SchauderAux
end Existence
end EinsteinSmallDiameter
