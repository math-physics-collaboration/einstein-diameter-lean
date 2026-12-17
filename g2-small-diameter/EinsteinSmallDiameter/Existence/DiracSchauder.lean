import EinsteinSmallDiameter.Existence.GenericSchauder
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Interior `C^{1,α}` estimate for first-order systems of Dirac type (generic part)

The local interior estimate for `𝒟_𝖳` and `𝔻̂`, with the proof by Route A:
a first-order system `∑ⱼ Aⱼ(x)∂ⱼu + B(x)u = f` whose coefficients admit a first-order left factor
`Kᵢ(x)` with `KᵢAⱼ + KⱼAᵢ = 2gᵢⱼ Id` (`g` uniformly elliptic, symmetric) is turned into a weak
second-order system with SCALAR principal part `gᵢⱼ` (`dirac_weak_form`), to which the
componentwise Schauder estimate `interior_schauder_diagonal_system_symm` applies; the lower-order
terms are absorbed by the iteration lemma `absorb_lemma`.

Everything is on `ℝ⁷ = EuclideanSpace ℝ (Fin 7)`; unknowns in `ℝᴺ`, equations in `ℝᴿ`.

Lemmas: `dirac_weak_form`, `absorb_lemma`, `dirac_interior_estimate`.
-/

open MeasureTheory Metric Set
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "R7" => EuclideanSpace ℝ (Fin 7)

variable {N R : ℕ}

local notation "VN" => EuclideanSpace ℝ (Fin N)
local notation "WR" => EuclideanSpace ℝ (Fin R)

/-- `∂ⱼ u (x) = Du(x) eⱼ`. -/
noncomputable def pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : R7 → F) (j : Fin 7) (x : R7) : F :=
  fderiv ℝ u x (EuclideanSpace.single j 1)

/-- `∫ Dg(x) v dx = 0` for `C¹` compactly supported `g` on `ℝ⁷`. -/
theorem integral_fderiv_apply_eq_zero_R7 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : R7 → G} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v : R7) :
    ∫ x, fderiv ℝ g x v = 0 := by
  have hd : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : HasCompactSupport (fun x => fderiv ℝ g x v) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : R7 →L[ℝ] G => L v) (by simp)
  have h1 := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := fun _ : R7 => (1:ℝ)) (g := g) (v := v) (by simp)
    (by simpa using hd.integrable_of_hasCompactSupport hcs)
    (by simpa using (hg.continuous.integrable_of_hasCompactSupport hc))
    (fun x _ => differentiableAt_const _) (fun x _ => hg.differentiable one_ne_zero x)
  simpa using h1

/-- Continuous on `U`, zero off a compact `K ⊆ U`: integrable. -/
theorem integrable_of_continuousOn_of_zero_R7 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U K : Set R7} (hK : IsCompact K) (hKU : K ⊆ U) {F : R7 → V} (hF : ContinuousOn F U)
    (hz : ∀ x ∉ K, F x = 0) : Integrable F := by
  have h1 : IntegrableOn F K := (hF.mono hKU).integrableOn_compact hK
  exact (integrableOn_iff_integrable_of_support_subset
    (fun x hx => by by_contra h; exact hx (hz x h))).1 h1

/-- `Dg(x) v` is integrable for `C¹` compactly supported `g`. -/
theorem integrable_fderiv_apply_R7 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : R7 → G} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v : R7) :
    Integrable (fun x => fderiv ℝ g x v) := by
  have hd : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : HasCompactSupport (fun x => fderiv ℝ g x v) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : R7 →L[ℝ] G => L v) (by simp)
  exact hd.integrable_of_hasCompactSupport hcs

/-- Local version: `F` is `C¹` on `U` and vanishes off a compact `T ⊆ U`. -/
theorem integral_fderiv_apply_eq_zero_local {U : Set R7} (hU : IsOpen U) {T : Set R7}
    (hT : IsCompact T) (hTU : T ⊆ U) {F : R7 → ℝ} (hF : ContDiffOn ℝ 1 F U)
    (hz : ∀ x ∉ T, F x = 0) (v : R7) :
    Integrable (fun x => fderiv ℝ F x v) ∧ ∫ x, fderiv ℝ F x v = 0 := by
  have hg : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ T
    · exact hF.contDiffAt (hU.mem_nhds (hTU hx))
    · have : F =ᶠ[nhds x] fun _ => 0 :=
        Filter.eventually_of_mem (hT.isClosed.isOpen_compl.mem_nhds hx) (fun y hy => hz y hy)
      exact (contDiffAt_const).congr_of_eventuallyEq this
  have hc := HasCompactSupport.intro hT (fun x hx => hz x hx)
  exact ⟨integrable_fderiv_apply_R7 hg hc v, integral_fderiv_apply_eq_zero_R7 hg hc v⟩

/-- Product rule for `y ↦ ⟨B(y) u(y), ∂ᵢψ(y)⟩` at a point of `U`. -/
theorem fderiv_inner_term {U : Set R7} (hU : IsOpen U) (Bm : R7 → (VN →L[ℝ] VN)) (u ψ : R7 → VN)
    (hB : ContDiffOn ℝ 1 Bm U) (hu : ContDiffOn ℝ 1 u U) (hψ : ContDiff ℝ ∞ ψ) {x : R7}
    (hx : x ∈ U) (i j : Fin 7) :
    fderiv ℝ (fun y => ⟪Bm y (u y), pd ψ i y⟫) x (EuclideanSpace.single j 1) =
      ⟪Bm x (u x), fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)⟫ +
      (⟪Bm x (pd u j x), pd ψ i x⟫ + ⟪pd Bm j x (u x), pd ψ i x⟫) := by
  have hBd : DifferentiableAt ℝ Bm x := (hB.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have hud : DifferentiableAt ℝ u x := (hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have hψ2 : ContDiff ℝ 2 ψ := by simpa using contDiff_infty.mp hψ 2
  have hdf : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    ((hψ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  have h1 := hBd.hasFDerivAt.clm_apply hud.hasFDerivAt
  have h2 : HasFDerivAt (fun y => pd ψ i y) ((fderiv ℝ (fderiv ℝ ψ) x).flip (EuclideanSpace.single i 1)) x := by
    have := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single i (1:ℝ) : R7) x)
    simpa [pd] using this
  have h3 := h1.inner ℝ h2
  rw [h3.fderiv]
  simp [fderivInnerCLM_apply, pd, inner_add_left]


/-- **Lemma (weak divergence form of a Dirac-type system).** On an open `U`, let `Aⱼ, Kᵢ` be `C¹`
fields of linear maps with `KᵢAⱼ + KⱼAᵢ = 2gᵢⱼ Id`, `u` a `C¹` solution of
`∑ⱼ Aⱼ ∂ⱼu = w` (`w` continuous). Then for every smooth `ψ` with compact support in `U`:
`∫ ∑ᵢⱼ gᵢⱼ ⟨∂ⱼu, ∂ᵢψ⟩ = ∫ ∑ᵢ ⟨Gᵢ, ∂ᵢψ⟩` with
`Gᵢ = Kᵢ w + ½ ∑ⱼ ∂ⱼ(KᵢAⱼ - KⱼAᵢ) u`.
Proof: `∑ᵢ ⟨Kᵢw, ∂ᵢψ⟩ = ∑ᵢⱼ ⟨KᵢAⱼ∂ⱼu, ∂ᵢψ⟩`; split `KᵢAⱼ` into its symmetric part `gᵢⱼ` and
antisymmetric part `½Bᵢⱼ`; for the latter integrate by parts in `xⱼ` (moving `∂ⱼ` off `u`:
`integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable` or the one-dimensional
`integral_mul_deriv_eq_deriv_mul` with Fubini; boundary terms vanish by compact support): the
term with `∂ᵢ∂ⱼψ` cancels by antisymmetry of `B` and symmetry of second derivatives
(`second_derivative_symmetric`), leaving `-½ ∑ᵢⱼ ⟨(∂ⱼBᵢⱼ)u, ∂ᵢψ⟩`. Only `C¹` of `u` is used. -/
theorem dirac_weak_form {U : Set R7} (hU : IsOpen U) (A : Fin 7 → R7 → (VN →L[ℝ] WR))
    (K : Fin 7 → R7 → (WR →L[ℝ] VN)) (g : R7 → Matrix (Fin 7) (Fin 7) ℝ)
    (hfac : ∀ x ∈ U, ∀ i j, (K i x).comp (A j x) + (K j x).comp (A i x) =
      (2 * g x i j) • ContinuousLinearMap.id ℝ VN)
    (hA : ∀ j, ContDiffOn ℝ 1 (A j) U) (hK : ∀ i, ContDiffOn ℝ 1 (K i) U)
    (u : R7 → VN) (hu : ContDiffOn ℝ 1 u U) (w : R7 → WR) (hw : ContinuousOn w U)
    (heq : ∀ x ∈ U, ∑ j, A j x (pd u j x) = w x)
    (ψ : R7 → VN) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    ∫ x, ∑ i, ∑ j, g x i j * ⟪pd u j x, pd ψ i x⟫ =
      ∫ x, ∑ i, ⟪K i x (w x) + (1 / 2 : ℝ) • ∑ j,
        pd (fun y => (K i y).comp (A j y) - (K j y).comp (A i y)) j x (u x), pd ψ i x⟫ := by
  classical
  have hTc : IsCompact (tsupport ψ) := hψc
  have hpdψ : ∀ i x, x ∉ tsupport ψ → pd ψ i x = 0 := fun i x hx => by
    simp [pd, fderiv_of_notMem_tsupport ℝ hx]
  have hψ2 : ContDiff ℝ 2 ψ := by simpa using contDiff_infty.mp hψ 2
  let Bm : Fin 7 → Fin 7 → R7 → (VN →L[ℝ] VN) :=
    fun i j y => (K i y).comp (A j y) - (K j y).comp (A i y)
  have hBmC : ∀ i j, ContDiffOn ℝ 1 (Bm i j) U := fun i j =>
    ((hK i).clm_comp (hA j)).sub ((hK j).clm_comp (hA i))
  have hBanti : ∀ i j y, Bm i j y = - Bm j i y := fun i j y => by simp [Bm]
  have hpdC : ∀ i, ContDiff ℝ 1 (fun y => pd ψ i y) := fun i => by
    have := (hψ2.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiff_const (c := (EuclideanSpace.single i (1:ℝ) : R7)))
    simpa [pd] using this
  have hpdCt : ∀ i, Continuous (fun y => pd ψ i y) := fun i => (hpdC i).continuous
  set TK : R7 → ℝ := fun x => ∑ i, ⟪K i x (w x), pd ψ i x⟫ with hTK
  set TG : R7 → ℝ := fun x => ∑ i, ∑ j, g x i j * ⟪pd u j x, pd ψ i x⟫ with hTG
  set T2 : R7 → ℝ := fun x => ∑ i, ∑ j, ⟪Bm i j x (pd u j x), pd ψ i x⟫ with hT2
  set T3 : R7 → ℝ := fun x => ∑ i, ∑ j, ⟪pd (Bm i j) j x (u x), pd ψ i x⟫ with hT3
  have hpt1 : ∀ x, TG x = TK x - (1 / 2 : ℝ) * T2 x := by
    intro x
    by_cases hxT : x ∈ tsupport ψ
    · have hx : x ∈ U := hψU hxT
      have hij : ∀ i j, ⟪K i x (A j x (pd u j x)), pd ψ i x⟫ =
          g x i j * ⟪pd u j x, pd ψ i x⟫ + (1 / 2 : ℝ) * ⟪Bm i j x (pd u j x), pd ψ i x⟫ := by
        intro i j
        have h := congrArg (fun L => L (pd u j x)) (hfac x hx i j)
        simp only [add_apply, ContinuousLinearMap.comp_apply,
          smul_apply, ContinuousLinearMap.id_apply] at h
        have h2 : K i x (A j x (pd u j x)) = g x i j • pd u j x +
            (1 / 2 : ℝ) • Bm i j x (pd u j x) := by
          simp only [Bm, sub_apply, ContinuousLinearMap.comp_apply]
          have h3 : K j x (A i x (pd u j x)) = (2 * g x i j) • pd u j x -
              K i x (A j x (pd u j x)) := eq_sub_of_add_eq' h
          rw [h3]; module
        rw [h2, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have : TK x = ∑ i, ∑ j, (g x i j * ⟪pd u j x, pd ψ i x⟫ +
          (1 / 2 : ℝ) * ⟪Bm i j x (pd u j x), pd ψ i x⟫) := by
        simp only [hTK]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← heq x hx, map_sum, sum_inner]
        exact Finset.sum_congr rfl fun j _ => hij i j
      rw [this]
      simp only [hTG, hT2, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · simp [hTG, hTK, hT2, hpdψ _ x hxT]
  have hFC : ∀ i j, ContDiffOn ℝ 1 (fun y => ⟪Bm i j y (u y), pd ψ i y⟫) U := fun i j =>
    ((hBmC i j).clm_apply hu).inner ℝ (hpdC i).contDiffOn
  have hzero : ∀ i j x, x ∉ tsupport ψ → (fun y => ⟪Bm i j y (u y), pd ψ i y⟫) x = 0 := by
    intro i j x hx; simp [hpdψ i x hx]
  have hpt2 : ∀ x, T2 x + T3 x = ∑ i, ∑ j, fderiv ℝ (fun y => ⟪Bm i j y (u y), pd ψ i y⟫) x
      (EuclideanSpace.single j 1) := by
    intro x
    by_cases hxT : x ∈ tsupport ψ
    · have hx : x ∈ U := hψU hxT
      have hsym : ∀ v w, fderiv ℝ (fderiv ℝ ψ) x v w = fderiv ℝ (fderiv ℝ ψ) x w v :=
        (hψ2.contDiffAt).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
      simp_rw [fderiv_inner_term hU _ u ψ (hBmC _ _) hu hψ hx]
      simp only [hT2, hT3, Finset.sum_add_distrib]
      have hS : ∑ i : Fin 7, ∑ j : Fin 7, ⟪Bm i j x (u x), fderiv ℝ (fderiv ℝ ψ) x
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)⟫ = 0 := by
        have h1 : ∑ i : Fin 7, ∑ j : Fin 7, ⟪Bm i j x (u x), fderiv ℝ (fderiv ℝ ψ) x
            (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)⟫ =
            -∑ i : Fin 7, ∑ j : Fin 7, ⟪Bm i j x (u x), fderiv ℝ (fderiv ℝ ψ) x
            (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)⟫ := by
          conv_lhs => rw [Finset.sum_comm]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hBanti j i x, hsym]
          simp [inner_neg_left]
        linarith
      rw [hS]; ring
    · have h0 : ∀ i j, fderiv ℝ (fun y => ⟪Bm i j y (u y), pd ψ i y⟫) x = 0 := by
        intro i j
        have : (fun y => ⟪Bm i j y (u y), pd ψ i y⟫) =ᶠ[nhds x] fun _ => 0 :=
          Filter.eventually_of_mem (hTc.isClosed.isOpen_compl.mem_nhds hxT)
            (fun y hy => hzero i j y hy)
        rw [this.fderiv_eq]; simp
      simp [hT2, hT3, h0, hpdψ _ x hxT]
  -- continuity and integrability
  have hdu : ∀ j, ContinuousOn (fun x => pd u j x) U := fun j => by
    have := (hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      (continuousOn_const (c := (EuclideanSpace.single j (1:ℝ) : R7)))
    simpa [pd] using this
  have hdB : ∀ i j, ContinuousOn (fun x => pd (Bm i j) j x) U := fun i j => by
    have := ((hBmC i j).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      (continuousOn_const (c := (EuclideanSpace.single j (1:ℝ) : R7)))
    simpa [pd] using this
  have hiK : Integrable TK := by
    refine integrable_of_continuousOn_of_zero_R7 hTc hψU (F := TK) ?_ ?_
    · refine continuousOn_finsetSum _ fun i _ => ContinuousOn.inner ?_ (hpdCt i).continuousOn
      exact ((hK i).continuousOn).clm_apply hw
    · intro x hx; simp [hTK, hpdψ _ x hx]
  have hi2 : Integrable T2 := by
    refine integrable_of_continuousOn_of_zero_R7 hTc hψU (F := T2) ?_ ?_
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        ContinuousOn.inner ?_ (hpdCt i).continuousOn
      exact ((hBmC i j).continuousOn).clm_apply (hdu j)
    · intro x hx; simp [hT2, hpdψ _ x hx]
  have hi3 : Integrable T3 := by
    refine integrable_of_continuousOn_of_zero_R7 hTc hψU (F := T3) ?_ ?_
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        ContinuousOn.inner ?_ (hpdCt i).continuousOn
      exact (hdB i j).clm_apply hu.continuousOn
    · intro x hx; simp [hT3, hpdψ _ x hx]
  have hFz := fun i j => integral_fderiv_apply_eq_zero_local hU hTc hψU (hFC i j) (hzero i j)
    (EuclideanSpace.single j (1:ℝ) : R7)
  have h23 : (∫ x, T2 x) + ∫ x, T3 x = 0 := by
    rw [← integral_add hi2 hi3]
    simp_rw [hpt2]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hFz i j).1]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hFz i j).1]
    exact Finset.sum_eq_zero fun j _ => (hFz i j).2
  have hpt3 : ∀ x, (∑ i, ⟪K i x (w x) + (1 / 2 : ℝ) • ∑ j,
        pd (fun y => (K i y).comp (A j y) - (K j y).comp (A i y)) j x (u x), pd ψ i x⟫) =
      TK x + (1 / 2 : ℝ) * T3 x := by
    intro x
    simp only [hTK, hT3, inner_add_left, real_inner_smul_left, sum_inner, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rfl
  simp_rw [hpt3]
  show ∫ x, TG x = ∫ x, (TK x + (1 / 2 : ℝ) * T3 x)
  simp_rw [hpt1]
  rw [integral_sub hiK (hi2.const_mul _), integral_add hiK (hi3.const_mul _), integral_const_mul,
    integral_const_mul]
  linarith

/-- **Lemma (iteration / absorption lemma; Giaquinta-Martinazzi, Lemma 6.1).** For
`0 ≤ θ < 1`, `β > 0` there is `c` such that: if `f ≥ 0` is bounded on `[r₀, r₁]` and
`f t ≤ θ f s + A (s - t)^{-β} + B` whenever `r₀ ≤ t < s ≤ r₁`, then
`f r₀ ≤ c (A (r₁ - r₀)^{-β} + B)`. Proof: iterate along `tₖ₊₁ = tₖ + (1-τ)τᵏ(r₁ - r₀)` with
`τ^β > θ` (`τ ∈ (0,1)`); the geometric series converges and the remainder `θᵏ f(tₖ) → 0` by
boundedness. -/
theorem absorb_lemma {θ β : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hβ : 0 < β) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (f : ℝ → ℝ) (r₀ r₁ A B : ℝ), r₀ < r₁ → 0 ≤ A → 0 ≤ B →
      (∀ t ∈ Icc r₀ r₁, 0 ≤ f t) → BddAbove (f '' Icc r₀ r₁) →
      (∀ t s, r₀ ≤ t → t < s → s ≤ r₁ → f t ≤ θ * f s + A * (s - t) ^ (-β) + B) →
      f r₀ ≤ c * (A * (r₁ - r₀) ^ (-β) + B) := by
  set τ : ℝ := ((1 + θ) / 2) ^ (1 / β) with hτ
  have h1θ : 0 < (1 + θ) / 2 := by linarith
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos h1θ _
  have hτ1 : τ < 1 := by
    rw [hτ]; exact Real.rpow_lt_one h1θ.le (by linarith) (by positivity)
  set q : ℝ := τ ^ (-β) with hq
  have hqv : q = 2 / (1 + θ) := by
    rw [hq, hτ, ← Real.rpow_mul h1θ.le]
    have : 1 / β * -β = -1 := by field_simp
    rw [this, Real.rpow_neg_one]; field_simp
  have hρ : θ * q < 1 := by
    rw [hqv]; rw [mul_div_assoc', div_lt_one (by linarith)]; linarith
  have hρ0 : 0 ≤ θ * q := by rw [hqv]; positivity
  have hq0 : 0 < q := by rw [hqv]; positivity
  set c₁ : ℝ := ((1 - τ) ^ (-β)) / (1 - θ * q) with hc₁
  set c₂ : ℝ := 1 / (1 - θ) with hc₂
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]; have : 0 < 1 - τ := by linarith
    have := Real.rpow_pos_of_pos this (-β)
    exact div_nonneg this.le (by linarith)
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; exact div_nonneg zero_le_one (by linarith)
  refine ⟨c₁ + c₂, by positivity, ?_⟩
  intro f r₀ r₁ A B hr hA hB hf0 hbdd hrec
  obtain ⟨S, hS⟩ := hbdd
  set h : ℝ := r₁ - r₀ with hh
  have hh0 : 0 < h := by rw [hh]; linarith
  let t : ℕ → ℝ := fun k => r₀ + (1 - τ ^ k) * h
  have htk : ∀ k, t k ∈ Icc r₀ r₁ := fun k => by
    have h1 : 0 < τ ^ k := pow_pos hτ0 k
    have h2 : τ ^ k ≤ 1 := pow_le_one₀ hτ0.le hτ1.le
    constructor
    · show r₀ ≤ r₀ + (1 - τ ^ k) * h
      nlinarith
    · show r₀ + (1 - τ ^ k) * h ≤ r₁
      nlinarith
  have hstep : ∀ k, t (k+1) - t k = (1 - τ) * τ ^ k * h := fun k => by
    show r₀ + (1 - τ ^ (k+1)) * h - (r₀ + (1 - τ ^ k) * h) = _
    ring
  have hind : ∀ n : ℕ, f r₀ ≤ θ ^ n * f (t n) +
      ∑ k ∈ Finset.range n, θ ^ k * (A * ((1 - τ) * h) ^ (-β) * q ^ k + B) := by
    intro n
    induction n with
    | zero => simp [t]
    | succ n ih =>
      have hpos : 0 < (1 - τ) * τ ^ n * h := by
        have : 0 < 1 - τ := by linarith
        positivity
      have hr := hrec (t n) (t (n+1)) (htk n).1 (by have := hstep n; linarith) (htk (n+1)).2
      rw [hstep n] at hr
      have hpow : ((1 - τ) * τ ^ n * h) ^ (-β) = ((1 - τ) * h) ^ (-β) * q ^ n := by
        have : (1 - τ) * τ ^ n * h = ((1 - τ) * h) * τ ^ n := by ring
        rw [this, Real.mul_rpow (by have : 0 < 1 - τ := by linarith
                                    positivity) (pow_pos hτ0 n).le]
        congr 1
        rw [hq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hτ0.le,
          ← Real.rpow_mul hτ0.le, mul_comm]
      rw [hpow] at hr
      rw [Finset.sum_range_succ]
      have hθn : 0 ≤ θ ^ n := pow_nonneg hθ0 n
      have := mul_le_mul_of_nonneg_left hr hθn
      calc f r₀ ≤ _ := ih
        _ ≤ _ := by rw [pow_succ]; linarith [this]
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, θ ^ k * (A * ((1 - τ) * h) ^ (-β) * q ^ k + B)
      ≤ c₁ * (A * h ^ (-β)) + c₂ * B := by
    intro n
    have hga : ∀ k, θ ^ k * (A * ((1 - τ) * h) ^ (-β) * q ^ k + B)
        = (A * ((1 - τ) * h) ^ (-β)) * (θ * q) ^ k + B * θ ^ k := fun k => by
      rw [mul_pow]; ring
    simp_rw [hga]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hgeo : ∀ {x : ℝ}, 0 ≤ x → x < 1 → ∑ i ∈ Finset.range n, x ^ i ≤ (1 - x)⁻¹ :=
      fun {x} h0 h1 => sum_le_hasSum _ (fun i _ => pow_nonneg h0 i) (hasSum_geometric_of_lt_one h0 h1)
    have g1 := hgeo hρ0 hρ
    have g2 := hgeo hθ0 hθ
    have hX : ((1 - τ) * h) ^ (-β) = (1 - τ) ^ (-β) * h ^ (-β) :=
      Real.mul_rpow (by linarith) hh0.le
    have hX0 : 0 ≤ A * ((1 - τ) * h) ^ (-β) :=
      mul_nonneg hA (Real.rpow_nonneg (by nlinarith) _)
    have e1 := mul_le_mul_of_nonneg_left g1 hX0
    have e2 := mul_le_mul_of_nonneg_left g2 hB
    have : A * ((1 - τ) * h) ^ (-β) * (1 - θ * q)⁻¹ = c₁ * (A * h ^ (-β)) := by
      rw [hX, hc₁]; field_simp
    have h3 : B * (1 - θ)⁻¹ = c₂ * B := by rw [hc₂]; field_simp
    rw [this] at e1; linarith
  have hlim : Filter.Tendsto (fun n : ℕ => θ ^ n * S + (c₁ * (A * h ^ (-β)) + c₂ * B)) Filter.atTop
      (nhds (0 * S + (c₁ * (A * h ^ (-β)) + c₂ * B))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ).mul_const S).add_const _
  have hfin : f r₀ ≤ 0 * S + (c₁ * (A * h ^ (-β)) + c₂ * B) := by
    refine ge_of_tendsto' hlim fun n => ?_
    have h1 := hS ⟨t n, htk n, rfl⟩
    have := mul_le_mul_of_nonneg_left h1 (pow_nonneg hθ0 n)
    linarith [hind n, hsum n]
  have hhp : 0 ≤ h ^ (-β) := Real.rpow_nonneg hh0.le _
  have : 0 ≤ A * h ^ (-β) := mul_nonneg hA hhp
  nlinarith [mul_nonneg hc₂0 this, mul_nonneg hc₁0 hB]

theorem norm_clm_apply_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P Q : E →L[ℝ] F) (v w : E) :
    ‖P v - Q w‖ ≤ ‖P - Q‖ * ‖v‖ + ‖Q‖ * ‖v - w‖ := by
  have : P v - Q w = (P - Q) v + Q (v - w) := by simp
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
    (ContinuousLinearMap.le_opNorm _ _))

theorem norm_clm_comp_sub_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P P' : F →L[ℝ] G) (Q Q' : E →L[ℝ] F) :
    ‖P.comp Q - P'.comp Q'‖ ≤ ‖P - P'‖ * ‖Q‖ + ‖P'‖ * ‖Q - Q'‖ := by
  have : P.comp Q - P'.comp Q' = (P - P').comp Q + P'.comp (Q - Q') := by ext; simp
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
    (ContinuousLinearMap.opNorm_comp_le _ _))

theorem norm_pd_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : R7 → F) (j : Fin 7)
    (x : R7) : ‖pd φ j x‖ ≤ ‖fderiv ℝ φ x‖ := by
  unfold pd
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  simp [PiLp.norm_single]

theorem norm_pd_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : R7 → F)
    (j : Fin 7) (x z : R7) : ‖pd φ j x - pd φ j z‖ ≤ ‖fderiv ℝ φ x - fderiv ℝ φ z‖ := by
  unfold pd
  rw [← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  simp [PiLp.norm_single]

theorem le_rpow_mul_rpow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {d δ : ℝ} (hd : 0 ≤ d)
    (hdδ : d ≤ δ) : d ≤ d ^ α * δ ^ (1 - α) := by
  have h1 : d = d ^ α * d ^ (1 - α) := by
    rw [← Real.rpow_add' hd (by linarith)]; simp
  calc d = d ^ α * d ^ (1 - α) := h1
    _ ≤ d ^ α * δ ^ (1 - α) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd hdδ (by linarith)) (Real.rpow_nonneg hd _)

/-- `∂ⱼ` of the antisymmetrised product `KᵢAⱼ - KⱼAᵢ`. -/
theorem pd_Bm_eq {K : Fin 7 → R7 → (WR →L[ℝ] VN)} {A : Fin 7 → R7 → (VN →L[ℝ] WR)} {x : R7}
    (hK : ∀ i, DifferentiableAt ℝ (K i) x) (hA : ∀ j, DifferentiableAt ℝ (A j) x) (i j : Fin 7) :
    pd (fun y => (K i y).comp (A j y) - (K j y).comp (A i y)) j x =
      ((K i x).comp (pd (A j) j x) + (pd (K i) j x).comp (A j x)) -
        ((K j x).comp (pd (A i) j x) + (pd (K j) j x).comp (A i x)) := by
  have h1 := (hK i).hasFDerivAt.clm_comp (hA j).hasFDerivAt
  have h2 := (hK j).hasFDerivAt.clm_comp (hA i).hasFDerivAt
  unfold pd
  have h3 := (h1.sub h2).fderiv
  rw [show (fun y => (K i y).comp (A j y) - (K j y).comp (A i y)) =
    (fun y => (K i y).comp (A j y)) - (fun y => (K j y).comp (A i y)) from rfl, h3]
  simp [pd]

theorem comp_sub_le_aux {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P P' : F →L[ℝ] G) (Q Q' : E →L[ℝ] F) {L b c : ℝ} (hP' : ‖P'‖ ≤ L) (hQ : ‖Q‖ ≤ L)
    (hPP : ‖P - P'‖ ≤ b) (hQQ : ‖Q - Q'‖ ≤ c) : ‖P.comp Q - P'.comp Q'‖ ≤ b * L + L * c := by
  refine (norm_clm_comp_sub_le P P' Q Q').trans ?_
  have h0 : 0 ≤ ‖P - P'‖ := norm_nonneg _
  have h1 : 0 ≤ ‖P'‖ := norm_nonneg _
  have := mul_le_mul hPP hQ (norm_nonneg _) (h0.trans hPP)
  have := mul_le_mul hP' hQQ (norm_nonneg _) (h1.trans hP')
  linarith

/-- The `Gᵢ` of `dirac_weak_form` with `w = f - B u`. -/
noncomputable def Gfun (A : Fin 7 → R7 → (VN →L[ℝ] WR)) (K : Fin 7 → R7 → (WR →L[ℝ] VN))
    (B : R7 → (VN →L[ℝ] WR)) (u : R7 → VN) (f : R7 → WR) (x : R7) (i : Fin 7) : VN :=
  K i x (f x - B x (u x)) + (1 / 2 : ℝ) • ∑ j,
    pd (fun y => (K i y).comp (A j y) - (K j y).comp (A i y)) j x (u x)

theorem norm_pdBm_le {K : Fin 7 → R7 → (WR →L[ℝ] VN)} {A : Fin 7 → R7 → (VN →L[ℝ] WR)}
    {x : R7} {L : ℝ} (hK : ∀ i, DifferentiableAt ℝ (K i) x) (hA : ∀ j, DifferentiableAt ℝ (A j) x)
    (hb : ∀ j, ‖A j x‖ ≤ L ∧ ‖K j x‖ ≤ L ∧ ‖fderiv ℝ (A j) x‖ ≤ L ∧ ‖fderiv ℝ (K j) x‖ ≤ L)
    (i j : Fin 7) :
    ‖pd (fun y => (K i y).comp (A j y) - (K j y).comp (A i y)) j x‖ ≤ 4 * L ^ 2 := by
  rw [pd_Bm_eq hK hA i j]
  have t : ∀ a b : Fin 7, ‖(K a x).comp (pd (A b) j x)‖ ≤ L ^ 2 ∧
      ‖(pd (K a) j x).comp (A b x)‖ ≤ L ^ 2 := fun a b => by
    obtain ⟨h1, h2, h3, h4⟩ := hb a
    obtain ⟨h1', h2', h3', h4'⟩ := hb b
    have e1 := (norm_pd_le (A b) j x).trans h3'
    have e2 := (norm_pd_le (K a) j x).trans h4
    constructor
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by rw [sq]; exact mul_le_mul h2 e1 (norm_nonneg _) ((norm_nonneg _).trans h2))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by rw [sq]; exact mul_le_mul e2 h1' (norm_nonneg _) ((norm_nonneg _).trans e2))
  have a1 := t i j
  have a2 := t j i
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le ((K i x).comp (pd (A j) j x)) ((pd (K i) j x).comp (A j x))
  have := norm_add_le ((K j x).comp (pd (A i) j x)) ((pd (K j) j x).comp (A i x))
  linarith [a1.1, a1.2, a2.1, a2.2]

theorem norm_pdBm_sub_le {K : Fin 7 → R7 → (WR →L[ℝ] VN)} {A : Fin 7 → R7 → (VN →L[ℝ] WR)}
    {x z : R7} {L a d : ℝ} (hL : 0 ≤ L)
    (hKx : ∀ i, DifferentiableAt ℝ (K i) x) (hAx : ∀ j, DifferentiableAt ℝ (A j) x)
    (hKz : ∀ i, DifferentiableAt ℝ (K i) z) (hAz : ∀ j, DifferentiableAt ℝ (A j) z)
    (hbx : ∀ j, ‖A j x‖ ≤ L ∧ ‖K j x‖ ≤ L ∧ ‖fderiv ℝ (A j) x‖ ≤ L ∧ ‖fderiv ℝ (K j) x‖ ≤ L)
    (hbz : ∀ j, ‖A j z‖ ≤ L ∧ ‖K j z‖ ≤ L ∧ ‖fderiv ℝ (A j) z‖ ≤ L ∧ ‖fderiv ℝ (K j) z‖ ≤ L)
    (hKl : ∀ i, ‖K i x - K i z‖ ≤ L * d) (hAl : ∀ j, ‖A j x - A j z‖ ≤ L * d)
    (hdK : ∀ i, ‖fderiv ℝ (K i) x - fderiv ℝ (K i) z‖ ≤ L * a)
    (hdA : ∀ j, ‖fderiv ℝ (A j) x - fderiv ℝ (A j) z‖ ≤ L * a) (hda : d ≤ a) (i j : Fin 7) :
    ‖pd (fun y => (K i y).comp (A j y) - (K j y).comp (A i y)) j x -
      pd (fun y => (K i y).comp (A j y) - (K j y).comp (A i y)) j z‖ ≤ 8 * L ^ 2 * a := by
  rw [pd_Bm_eq hKx hAx i j, pd_Bm_eq hKz hAz i j]
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  have t : ∀ p q : Fin 7,
      ‖(K p x).comp (pd (A q) j x) - (K p z).comp (pd (A q) j z)‖ ≤ 2 * L ^ 2 * a ∧
      ‖(pd (K p) j x).comp (A q x) - (pd (K p) j z).comp (A q z)‖ ≤ 2 * L ^ 2 * a := fun p q => by
    have hAq := (norm_pd_le (A q) j x).trans (hbx q).2.2.1
    have hKp := (norm_pd_le (K p) j z).trans (hbz p).2.2.2
    have hdq : ‖pd (A q) j x - pd (A q) j z‖ ≤ L * a := (norm_pd_sub_le _ _ _ _).trans (hdA q)
    have hdp : ‖pd (K p) j x - pd (K p) j z‖ ≤ L * a := (norm_pd_sub_le _ _ _ _).trans (hdK p)
    constructor
    · have := comp_sub_le_aux (K p x) (K p z) (pd (A q) j x) (pd (A q) j z) (hbz p).2.1 hAq
        (hKl p) hdq
      have h2 : L * d * L ≤ L * a * L := by gcongr
      nlinarith
    · have := comp_sub_le_aux (pd (K p) j x) (pd (K p) j z) (A q x) (A q z) hKp (hbx q).1
        hdp (hAl q)
      have h2 : L * (L * d) ≤ L * (L * a) := by gcongr
      nlinarith
  have a1 := t i j
  have a2 := t j i
  have eq : ((K i x).comp (pd (A j) j x) + (pd (K i) j x).comp (A j x) -
        ((K j x).comp (pd (A i) j x) + (pd (K j) j x).comp (A i x))) -
      ((K i z).comp (pd (A j) j z) + (pd (K i) j z).comp (A j z) -
        ((K j z).comp (pd (A i) j z) + (pd (K j) j z).comp (A i z))) =
      (((K i x).comp (pd (A j) j x) - (K i z).comp (pd (A j) j z)) +
        ((pd (K i) j x).comp (A j x) - (pd (K i) j z).comp (A j z))) -
      (((K j x).comp (pd (A i) j x) - (K j z).comp (pd (A i) j z)) +
        ((pd (K j) j x).comp (A i x) - (pd (K j) j z).comp (A i z))) := by abel
  rw [eq]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le ((K i x).comp (pd (A j) j x) - (K i z).comp (pd (A j) j z))
    ((pd (K i) j x).comp (A j x) - (pd (K i) j z).comp (A j z))
  have := norm_add_le ((K j x).comp (pd (A i) j x) - (K j z).comp (pd (A i) j z))
    ((pd (K j) j x).comp (A i x) - (pd (K j) j z).comp (A i z))
  linarith [a1.1, a1.2, a2.1, a2.2]

theorem Gfun_norm_le {A : Fin 7 → R7 → (VN →L[ℝ] WR)} {K : Fin 7 → R7 → (WR →L[ℝ] VN)}
    {B : R7 → (VN →L[ℝ] WR)} {u : R7 → VN} {f : R7 → WR} {x : R7} {L Mu Mf : ℝ} (hL : 0 ≤ L)
    (hKx : ∀ i, DifferentiableAt ℝ (K i) x) (hAx : ∀ j, DifferentiableAt ℝ (A j) x)
    (hbx : ∀ j, ‖A j x‖ ≤ L ∧ ‖K j x‖ ≤ L ∧ ‖fderiv ℝ (A j) x‖ ≤ L ∧ ‖fderiv ℝ (K j) x‖ ≤ L)
    (hBx : ‖B x‖ ≤ L) (hux : ‖u x‖ ≤ Mu) (hfx : ‖f x‖ ≤ Mf) (i : Fin 7) :
    ‖Gfun A K B u f x i‖ ≤ (L + 15 * L ^ 2) * (Mu + Mf) := by
  have hMu : 0 ≤ Mu := (norm_nonneg _).trans hux
  have hMf : 0 ≤ Mf := (norm_nonneg _).trans hfx
  unfold Gfun
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖K i x (f x - B x (u x))‖ ≤ L * (Mf + L * Mu) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine mul_le_mul (hbx i).2.1 ((norm_sub_le _ _).trans ?_) (norm_nonneg _) hL
    have := (ContinuousLinearMap.le_opNorm (B x) (u x))
    have := mul_le_mul hBx hux (norm_nonneg _) hL
    linarith
  have h2 : ‖(1 / 2 : ℝ) • ∑ j, pd (fun y => (K i y).comp (A j y) - (K j y).comp (A i y)) j x
      (u x)‖ ≤ 14 * L ^ 2 * Mu := by
    rw [norm_smul]
    have h3 : ‖∑ j, pd (fun y => (K i y).comp (A j y) - (K j y).comp (A i y)) j x (u x)‖ ≤
        ∑ j : Fin 7, 4 * L ^ 2 * Mu := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul (norm_pdBm_le hKx hAx hbx i j) hux (norm_nonneg _) (by positivity)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    push_cast at h3
    linarith [h3]
  have hLM : 0 ≤ L * Mf := mul_nonneg hL hMf
  have : 0 ≤ L ^ 2 * Mf := mul_nonneg (sq_nonneg L) hMf
  have : 0 ≤ L * Mu := mul_nonneg hL hMu
  nlinarith

theorem Gfun_sub_le {A : Fin 7 → R7 → (VN →L[ℝ] WR)} {K : Fin 7 → R7 → (WR →L[ℝ] VN)}
    {B : R7 → (VN →L[ℝ] WR)} {u : R7 → VN} {f : R7 → WR} {x z : R7}
    {L Mu Mf Kf S a d σ : ℝ} (hL : 0 ≤ L) (hKf : 0 ≤ Kf) (hS : 0 ≤ S) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hdaσ : d ≤ a * σ)
    (hKx : ∀ i, DifferentiableAt ℝ (K i) x) (hAx : ∀ j, DifferentiableAt ℝ (A j) x)
    (hKz : ∀ i, DifferentiableAt ℝ (K i) z) (hAz : ∀ j, DifferentiableAt ℝ (A j) z)
    (hbx : ∀ j, ‖A j x‖ ≤ L ∧ ‖K j x‖ ≤ L ∧ ‖fderiv ℝ (A j) x‖ ≤ L ∧ ‖fderiv ℝ (K j) x‖ ≤ L)
    (hbz : ∀ j, ‖A j z‖ ≤ L ∧ ‖K j z‖ ≤ L ∧ ‖fderiv ℝ (A j) z‖ ≤ L ∧ ‖fderiv ℝ (K j) z‖ ≤ L)
    (hKl : ∀ i, ‖K i x - K i z‖ ≤ L * d) (hAl : ∀ j, ‖A j x - A j z‖ ≤ L * d)
    (hdK : ∀ i, ‖fderiv ℝ (K i) x - fderiv ℝ (K i) z‖ ≤ L * a)
    (hdA : ∀ j, ‖fderiv ℝ (A j) x - fderiv ℝ (A j) z‖ ≤ L * a)
    (hBx : ‖B x‖ ≤ L) (hBz : ‖B z‖ ≤ L) (hBH : ‖B x - B z‖ ≤ L * a)
    (hux : ‖u x‖ ≤ Mu) (hfx : ‖f x‖ ≤ Mf) (hfH : ‖f x - f z‖ ≤ Kf * a)
    (hul : ‖u x - u z‖ ≤ S * d) (i : Fin 7) :
    ‖Gfun A K B u f x i - Gfun A K B u f z i‖ ≤
      a * ((L + 30 * L ^ 2) * (Mu + Mf + Kf) + 15 * L ^ 2 * S * σ) := by
  have hMu : 0 ≤ Mu := (norm_nonneg _).trans hux
  have hMf : 0 ≤ Mf := (norm_nonneg _).trans hfx
  have hda : d ≤ a := hdaσ.trans (by nlinarith)
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  -- the vector w = f - B u
  have hw1 : ‖f x - B x (u x)‖ ≤ Mf + L * Mu := by
    refine (norm_sub_le _ _).trans ?_
    have := ContinuousLinearMap.le_opNorm (B x) (u x)
    have := mul_le_mul hBx hux (norm_nonneg _) hL
    linarith
  have hBu : ‖B x (u x) - B z (u z)‖ ≤ L * a * Mu + L * (S * d) := by
    refine (norm_clm_apply_sub_le _ _ _ _).trans ?_
    have h1 := mul_le_mul hBH hux (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul hBz hul (norm_nonneg _) hL
    linarith
  have hw2 : ‖(f x - B x (u x)) - (f z - B z (u z))‖ ≤ Kf * a + (L * a * Mu + L * (S * d)) := by
    have : (f x - B x (u x)) - (f z - B z (u z)) = (f x - f z) - (B x (u x) - B z (u z)) := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add hfH hBu)
  have hT1 : ‖K i x (f x - B x (u x)) - K i z (f z - B z (u z))‖ ≤
      L * d * (Mf + L * Mu) + L * (Kf * a + (L * a * Mu + L * (S * d))) := by
    refine (norm_clm_apply_sub_le _ _ _ _).trans ?_
    have h1 := mul_le_mul (hKl i) hw1 (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (hbz i).2.1 hw2 (norm_nonneg _) hL
    linarith
  have hT3 : ∀ j : Fin 7, ‖pd (fun y => (K i y).comp (A j y) - (K j y).comp (A i y)) j x (u x) -
      pd (fun y => (K i y).comp (A j y) - (K j y).comp (A i y)) j z (u z)‖ ≤
      8 * L ^ 2 * a * Mu + 4 * L ^ 2 * (S * d) := fun j => by
    refine (norm_clm_apply_sub_le _ _ _ _).trans ?_
    have h1 := mul_le_mul (norm_pdBm_sub_le hL hKx hAx hKz hAz hbx hbz hKl hAl hdK hdA hda i j)
      hux (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (norm_pdBm_le hKz hAz hbz i j) hul (norm_nonneg _) (by positivity)
    linarith
  have hsum : ‖(1 / 2 : ℝ) • ∑ j, (pd (fun y => (K i y).comp (A j y) - (K j y).comp (A i y)) j x
      (u x) - pd (fun y => (K i y).comp (A j y) - (K j y).comp (A i y)) j z (u z))‖ ≤
      7 * (8 * L ^ 2 * a * Mu + 4 * L ^ 2 * (S * d)) / 2 := by
    rw [norm_smul]
    have h3 := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hT3 j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    push_cast at h3
    linarith [h3]
  have eq : Gfun A K B u f x i - Gfun A K B u f z i =
      (K i x (f x - B x (u x)) - K i z (f z - B z (u z))) + (1 / 2 : ℝ) • ∑ j,
        (pd (fun y => (K i y).comp (A j y) - (K j y).comp (A i y)) j x (u x) -
          pd (fun y => (K i y).comp (A j y) - (K j y).comp (A i y)) j z (u z)) := by
    unfold Gfun
    rw [Finset.sum_sub_distrib, smul_sub]; abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  have F1 : d * (L * (Mf + L * Mu)) ≤ a * (L * (Mf + L * Mu)) :=
    mul_le_mul_of_nonneg_right hda (by positivity)
  have F2 : (S * d) * (L ^ 2) ≤ (S * (a * σ)) * L ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdaσ hS) hL2
  have p1 : 0 ≤ a * L * Mu := by positivity
  have p2 : 0 ≤ L ^ 2 * a * Mf := by positivity
  have p3 : 0 ≤ L ^ 2 * a * Kf := by positivity
  nlinarith

theorem g_lip [Nontrivial VN] {K : Fin 7 → R7 → (WR →L[ℝ] VN)} {A : Fin 7 → R7 → (VN →L[ℝ] WR)}
    {g : R7 → Matrix (Fin 7) (Fin 7) ℝ} {x z : R7} {L d : ℝ}
    (hbx : ∀ j, ‖A j x‖ ≤ L ∧ ‖K j x‖ ≤ L) (hbz : ∀ j, ‖A j z‖ ≤ L ∧ ‖K j z‖ ≤ L)
    (hKl : ∀ i, ‖K i x - K i z‖ ≤ L * d) (hAl : ∀ j, ‖A j x - A j z‖ ≤ L * d)
    (hfx : ∀ i j, (K i x).comp (A j x) + (K j x).comp (A i x) =
      (2 * g x i j) • ContinuousLinearMap.id ℝ VN)
    (hfz : ∀ i j, (K i z).comp (A j z) + (K j z).comp (A i z) =
      (2 * g z i j) • ContinuousLinearMap.id ℝ VN) (i j : Fin 7) :
    |g x i j - g z i j| ≤ 2 * L ^ 2 * d := by
  have key : (2 * (g x i j - g z i j)) • ContinuousLinearMap.id ℝ VN =
      ((K i x).comp (A j x) + (K j x).comp (A i x)) -
        ((K i z).comp (A j z) + (K j z).comp (A i z)) := by
    rw [hfx, hfz, mul_sub]; exact sub_smul (2 * g x i j) (2 * g z i j) (ContinuousLinearMap.id ℝ VN)
  have h1 := congrArg norm key
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_mul] at h1
  have t : ∀ p q : Fin 7, ‖(K p x).comp (A q x) - (K p z).comp (A q z)‖ ≤ 2 * L ^ 2 * d := by
    intro p q
    have := comp_sub_le_aux (K p x) (K p z) (A q x) (A q z) (hbz p).2 (hbx q).1 (hKl p) (hAl q)
    nlinarith
  have e : ((K i x).comp (A j x) + (K j x).comp (A i x)) -
        ((K i z).comp (A j z) + (K j z).comp (A i z)) =
      ((K i x).comp (A j x) - (K i z).comp (A j z)) +
        ((K j x).comp (A i x) - (K j z).comp (A i z)) := by abel
  rw [e] at h1
  have h2 := (norm_add_le ((K i x).comp (A j x) - (K i z).comp (A j z))
    ((K j x).comp (A i x) - (K j z).comp (A i z)))
  have := t i j
  have := t j i
  norm_num at h1
  nlinarith [abs_nonneg (g x i j - g z i j)]

theorem rpow_mul_rpow_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {r : ℝ} (hr : 0 < r) :
    r ^ α * (4 * r) ^ (1 - α) ≤ 4 * r := by
  rw [Real.mul_rpow (by norm_num) hr.le, ← mul_assoc, mul_comm (r ^ α), mul_assoc,
    ← Real.rpow_add hr]
  simp only [add_sub_cancel, Real.rpow_one]
  have : (4 : ℝ) ^ (1 - α) ≤ 4 ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_one] at this
  nlinarith

theorem dirac_local_step {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) [Nontrivial VN] :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {A : Fin 7 → R7 → (VN →L[ℝ] WR)} {K : Fin 7 → R7 → (WR →L[ℝ] VN)}
      {g : R7 → Matrix (Fin 7) (Fin 7) ℝ} {B : R7 → (VN →L[ℝ] WR)} {u : R7 → VN} {f : R7 → WR}
      {x₀ : R7} {ρ' Mu Mf : ℝ} {Kf : ℝ≥0} (y : R7) (r S : ℝ),
      1 < ρ' → ContDiffOn ℝ 1 u (ball x₀ ρ') →
      (∀ j, ContDiffOn ℝ 1 (A j) (ball x₀ 1)) → (∀ i, ContDiffOn ℝ 1 (K i) (ball x₀ 1)) →
      (∀ x ∈ ball x₀ 1, ∀ j, ‖A j x‖ ≤ Lam ∧ ‖K j x‖ ≤ Lam ∧
        ‖fderiv ℝ (A j) x‖ ≤ Lam ∧ ‖fderiv ℝ (K j) x‖ ≤ Lam) →
      (∀ j, HolderOnWith Lam.toNNReal α
          (fderiv ℝ (A j)) (ball x₀ 1)) →
      (∀ j, HolderOnWith Lam.toNNReal α (fderiv ℝ (K j)) (ball x₀ 1)) →
      (∀ x ∈ ball x₀ 1, ∀ i j, (K i x).comp (A j x) + (K j x).comp (A i x) =
        (2 * g x i j) • ContinuousLinearMap.id ℝ VN) →
      (∀ x ∈ ball x₀ 1, ∀ i j, g x i j = g x j i) →
      (∀ x ∈ ball x₀ 1, ∀ ξ : Fin 7 → ℝ,
        lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, g x i j * ξ i * ξ j ∧
          ∑ i, ∑ j, g x i j * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2) →
      (∀ x ∈ ball x₀ 1, ‖B x‖ ≤ Lam) → HolderOnWith Lam.toNNReal α B (ball x₀ 1) →
      (∀ x ∈ ball x₀ 1, ∑ j, A j x (pd u j x) + B x (u x) = f x) →
      (∀ x ∈ ball x₀ 1, ‖u x‖ ≤ Mu) → (∀ x ∈ ball x₀ 1, ‖f x‖ ≤ Mf) →
      HolderOnWith Kf α f (ball x₀ 1) →
      0 < r → r ≤ 1 / 8 → ball y (4 * r) ⊆ ball x₀ 1 → 0 ≤ S →
      (∀ z ∈ ball y (2 * r), ‖fderiv ℝ u z‖ ≤ S) →
      (∀ z ∈ ball y r, ‖fderiv ℝ u z‖ ≤ C₁ * (Mu / r + (Lam + 15 * Lam ^ 2) * (Mu + Mf) +
        ((Lam + 30 * Lam ^ 2) * (Mu + Mf + Kf) + 15 * Lam ^ 2 * S * (4 * r) ^ (1 - (α : ℝ))) *
          r ^ (α : ℝ))) ∧
      (∀ z ∈ ball y r, ∀ z' ∈ ball y r, ‖fderiv ℝ u z - fderiv ℝ u z'‖ ≤
        C₁ * (Mu * r ^ (-(1 + (α : ℝ))) + (Lam + 15 * Lam ^ 2) * (Mu + Mf) * r ^ (-(α : ℝ)) +
          ((Lam + 30 * Lam ^ 2) * (Mu + Mf + Kf) + 15 * Lam ^ 2 * S * (4 * r) ^ (1 - (α : ℝ)))) *
          dist z z' ^ (α : ℝ)) := by
  classical
  obtain ⟨C₁, hC₁, H⟩ := interior_schauder_diagonal_system_symm (F := VN) hα hα1 (lam := lam)
    (Lam := Lam) (M := 2 * Lam ^ 2) hlam
  refine ⟨C₁, hC₁, ?_⟩
  intro A K g B u f x₀ ρ' Mu Mf Kf y r S hρ' hu hA hK hb hHA hHK hfac hgsym hell hB hHB heq hMu hMf
    hHf hr hr8 hsub hS hSb
  have hα0 : (0 : ℝ) < α := by exact_mod_cast hα
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hMu0 : 0 ≤ Mu := (norm_nonneg _).trans (hMu x₀ (mem_ball_self one_pos))
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf x₀ (mem_ball_self one_pos))
  have hL2 : 0 ≤ Lam ^ 2 := sq_nonneg Lam
  have hs4 : ball y (2 * r) ⊆ ball y (4 * r) := ball_subset_ball (by linarith)
  have hs1 : ball y (2 * r) ⊆ ball x₀ 1 := hs4.trans hsub
  have h41 : ball x₀ 1 ⊆ ball x₀ ρ' := ball_subset_ball hρ'.le
  have hdK : ∀ x ∈ ball x₀ 1, ∀ i, DifferentiableAt ℝ (K i) x := fun x hx i =>
    ((hK i).differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hx)
  have hdA : ∀ x ∈ ball x₀ 1, ∀ i, DifferentiableAt ℝ (A i) x := fun x hx i =>
    ((hA i).differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hx)
  have hdu : ∀ x ∈ ball x₀ 1, DifferentiableAt ℝ u x := fun x hx =>
    (hu.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (h41 hx))
  have hKlip : ∀ i, ∀ x ∈ ball x₀ 1, ∀ z ∈ ball x₀ 1, ‖K i x - K i z‖ ≤ Lam * dist x z := by
    intro i x hx z hz
    have := (convex_ball x₀ 1).norm_image_sub_le_of_norm_fderiv_le (f := K i)
      (fun w hw => hdK w hw i) (fun w hw => (hb w hw i).2.2.2) hz hx
    rwa [dist_eq_norm]
  have hAlip : ∀ i, ∀ x ∈ ball x₀ 1, ∀ z ∈ ball x₀ 1, ‖A i x - A i z‖ ≤ Lam * dist x z := by
    intro i x hx z hz
    have := (convex_ball x₀ 1).norm_image_sub_le_of_norm_fderiv_le (f := A i)
      (fun w hw => hdA w hw i) (fun w hw => (hb w hw i).2.2.1) hz hx
    rwa [dist_eq_norm]
  have hulip : ∀ x ∈ ball y (2 * r), ∀ z ∈ ball y (2 * r), ‖u x - u z‖ ≤ S * dist x z := by
    intro x hx z hz
    have := (convex_ball y (2 * r)).norm_image_sub_le_of_norm_fderiv_le (f := u)
      (fun w hw => hdu w (hs1 hw)) hSb hz hx
    rwa [dist_eq_norm]
  -- distances in the small ball
  have hdist : ∀ x ∈ ball y (2 * r), ∀ z ∈ ball y (2 * r), dist x z ≤ 4 * r := by
    intro x hx z hz
    have h1 := mem_ball.1 hx
    have h2 := mem_ball.1 hz
    have := dist_triangle_right x z y
    linarith
  have hσ0 : 0 ≤ (4 * r) ^ (1 - (α : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hσ1 : (4 * r) ^ (1 - (α : ℝ)) ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (by linarith)
  -- Hölder of `g`
  have hgH : ∀ i j, HolderOnWith (2 * Lam ^ 2).toNNReal α (fun x => g x i j) (ball y (2 * r)) := by
    intro i j
    refine SchauderAux.holderOnWith_of_dist_le fun x hx z hz => ?_
    have hx1 := hs1 hx
    have hz1 := hs1 hz
    have h := g_lip (K := K) (A := A) (g := g) (L := Lam) (d := dist x z)
      (fun j => ⟨(hb x hx1 j).1, (hb x hx1 j).2.1⟩) (fun j => ⟨(hb z hz1 j).1, (hb z hz1 j).2.1⟩)
      (fun i => hKlip i x hx1 z hz1) (fun j => hAlip j x hx1 z hz1)
      (fun i j => hfac x hx1 i j) (fun i j => hfac z hz1 i j) i j
    have hd := hdist x hx z hz
    have h1 := le_rpow_mul_rpow hα0.le hα1'.le (dist_nonneg (x := x) (y := z))
      (hd.trans (by linarith) : dist x z ≤ 1)
    rw [Real.one_rpow, mul_one] at h1
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    calc |g x i j - g z i j| ≤ 2 * Lam ^ 2 * dist x z := h
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hKa : (((2 * Lam ^ 2).toNNReal : ℝ≥0) : ℝ) * r ^ (α : ℝ) ≤ 2 * Lam ^ 2 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    have : r ^ (α : ℝ) ≤ 1 := Real.rpow_le_one hr.le (by linarith) hα0.le
    nlinarith
  -- the weak equation
  have hf_cont : ContinuousOn f (ball x₀ 1) := hHf.continuousOn hα0
  have hB_cont : ContinuousOn B (ball x₀ 1) := hHB.continuousOn hα0
  have hw : ContinuousOn (fun x => f x - B x (u x)) (ball y (2 * r)) :=
    (hf_cont.mono hs1).sub ((hB_cont.mono hs1).clm_apply ((hu.continuousOn.mono (hs1.trans h41))))
  have heq' : ∀ x ∈ ball y (2 * r), ∑ j, A j x (pd u j x) = f x - B x (u x) := fun x hx =>
    eq_sub_of_add_eq (heq x (hs1 hx))
  have hweak : ∀ ψ : R7 → VN, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball y (2 * r) →
      ∫ x, ∑ i, ∑ j, g x i j * ⟪fderiv ℝ u x (EuclideanSpace.single j 1),
        fderiv ℝ ψ x (EuclideanSpace.single i 1)⟫ =
      ∫ x, ((∑ i, ⟪Gfun A K B u f x i, fderiv ℝ ψ x (EuclideanSpace.single i 1)⟫) +
        ⟪(fun _ => (0 : VN)) x, ψ x⟫) := by
    intro ψ hψ hψc hψU
    have := dirac_weak_form (isOpen_ball (x := y) (ε := 2 * r)) A K g
      (fun x hx i j => hfac x (hs1 hx) i j) (fun j => (hA j).mono hs1) (fun i => (hK i).mono hs1)
      u (hu.mono (hs1.trans h41)) (fun x => f x - B x (u x)) hw heq' ψ hψ hψc hψU
    simpa [pd, Gfun] using this
  set M3 : ℝ := Mu + Mf + Kf with hM3
  have hKG0 : 0 ≤ (Lam + 30 * Lam ^ 2) * M3 + 15 * Lam ^ 2 * S * (4 * r) ^ (1 - (α : ℝ)) := by
    have : 0 ≤ M3 := by positivity
    positivity
  have hMG0 : 0 ≤ (Lam + 15 * Lam ^ 2) * (Mu + Mf) := by positivity
  have hHG : HolderOnWith (((Lam + 30 * Lam ^ 2) * M3 +
      15 * Lam ^ 2 * S * (4 * r) ^ (1 - (α : ℝ))).toNNReal) α
      (fun x i => Gfun A K B u f x i) (ball y (2 * r)) := by
    refine SchauderAux.holderOnWith_of_dist_le fun x hx z hz => ?_
    rw [Real.coe_toNNReal _ hKG0]
    have hd0 : 0 ≤ dist x z ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [dist_eq_norm]
    have hx1 := hs1 hx
    have hz1 := hs1 hz
    have hd := hdist x hx z hz
    have h1 := le_rpow_mul_rpow hα0.le hα1'.le (dist_nonneg (x := x) (y := z)) hd
    have hHdA : ∀ j, ‖fderiv ℝ (A j) x - fderiv ℝ (A j) z‖ ≤ Lam * dist x z ^ (α : ℝ) := fun j => by
      have := SchauderAux.holderOnWith_dist_le (hHA j) hx1 hz1
      rwa [dist_eq_norm, Real.coe_toNNReal _ hLam] at this
    have hHdK : ∀ j, ‖fderiv ℝ (K j) x - fderiv ℝ (K j) z‖ ≤ Lam * dist x z ^ (α : ℝ) := fun j => by
      have := SchauderAux.holderOnWith_dist_le (hHK j) hx1 hz1
      rwa [dist_eq_norm, Real.coe_toNNReal _ hLam] at this
    have hHB' : ‖B x - B z‖ ≤ Lam * dist x z ^ (α : ℝ) := by
      have := SchauderAux.holderOnWith_dist_le hHB hx1 hz1
      rwa [dist_eq_norm, Real.coe_toNNReal _ hLam] at this
    have hHf' : ‖f x - f z‖ ≤ Kf * dist x z ^ (α : ℝ) := by
      have := SchauderAux.holderOnWith_dist_le hHf hx1 hz1
      rwa [dist_eq_norm] at this
    refine (Gfun_sub_le (L := Lam) (Mu := Mu) (Mf := Mf) (Kf := Kf) (S := S) (a := dist x z ^ (α : ℝ))
      (d := dist x z) (σ := (4 * r) ^ (1 - (α : ℝ))) hLam Kf.2 hS hσ0 hσ1 hd0 dist_nonneg h1
      (hdK x hx1) (hdA x hx1) (hdK z hz1) (hdA z hz1) (hb x hx1) (hb z hz1)
      (fun i => hKlip i x hx1 z hz1) (fun j => hAlip j x hx1 z hz1) hHdK hHdA
      (hB x hx1) (hB z hz1) hHB' (hMu x hx1) (hMf x hx1) hHf' (hulip x hx z hz) i).trans (le_of_eq ?_)
    rw [hM3, mul_comm]
  have hGb : ∀ x ∈ ball y (2 * r), ‖(fun i => Gfun A K B u f x i)‖ ≤
      (((Lam + 15 * Lam ^ 2) * (Mu + Mf)).toNNReal : ℝ) := by
    intro x hx
    rw [Real.coe_toNNReal _ hMG0]
    refine (pi_norm_le_iff_of_nonneg hMG0).2 fun i => ?_
    exact Gfun_norm_le hLam (hdK x (hs1 hx)) (hdA x (hs1 hx)) (hb x (hs1 hx)) (hB x (hs1 hx))
      (hMu x (hs1 hx)) (hMf x (hs1 hx)) i
  have hres := H (a := g) (G := fun x i => Gfun A K B u f x i) (f := fun _ => (0 : VN)) (u := u)
    (x₀ := y) (r := r) (ρ' := 4 * r) (Ka := (2 * Lam ^ 2).toNNReal)
    (KG := ((Lam + 30 * Lam ^ 2) * M3 + 15 * Lam ^ 2 * S * (4 * r) ^ (1 - (α : ℝ))).toNNReal)
    (MG := ((Lam + 15 * Lam ^ 2) * (Mu + Mf)).toNNReal) (Mf := 0) (Mu := Mu.toNNReal)
    hr (by linarith) (hu.mono (hsub.trans h41)) (fun x hx i j => hgsym x (hs1 hx) i j)
    (fun x hx ξ => hell x (hs1 hx) ξ) hgH hKa hHG hGb continuousOn_const
    (fun x hx => by simp) (fun x hx => by rw [Real.coe_toNNReal _ hMu0]; exact hMu x (hs1 hx))
    hweak
  obtain ⟨h1, h2⟩ := hres
  simp only [NNReal.coe_zero, zero_mul, add_zero, Real.coe_toNNReal _ hMu0,
    Real.coe_toNNReal _ hMG0, Real.coe_toNNReal _ hKG0] at h2
  refine ⟨fun z hz => h2 z hz, fun z hz z' hz' => ?_⟩
  have h3 := SchauderAux.holderOnWith_dist_le h1 hz hz'
  rw [dist_eq_norm] at h3
  have hP1 : 0 ≤ r ^ (-(1 + (α : ℝ))) := Real.rpow_nonneg hr.le _
  have hP2 : 0 ≤ r ^ (-(α : ℝ)) := Real.rpow_nonneg hr.le _
  have hnn : 0 ≤ C₁ * (Mu * r ^ (-(1 + (α : ℝ))) + (Lam + 15 * Lam ^ 2) * (Mu + Mf) *
      r ^ (-(α : ℝ)) + ((Lam + 30 * Lam ^ 2) * M3 + 15 * Lam ^ 2 * S * (4 * r) ^ (1 - (α : ℝ)))) :=
    mul_nonneg hC₁ (by positivity)
  simp only [NNReal.coe_zero, zero_mul, add_zero, Real.coe_toNNReal _ hMu0,
    Real.coe_toNNReal _ hMG0, Real.coe_toNNReal _ hKG0] at h3
  rwa [Real.coe_toNNReal _ hnn] at h3

theorem rec_arith {C₁ c0 c1 cG ε Mu Mf M3 S r st rα σ : ℝ} (hC₁ : 0 ≤ C₁) (hc0 : 0 ≤ c0)
    (hc1 : 0 ≤ c1) (hcG : 0 ≤ cG) (hε : 0 < ε) (hεc : C₁ * c1 * ε ≤ 1 / 8) (hr : r = ε * st)
    (hst : 0 < st) (hst1 : st ≤ 1 / 4) (hMu : 0 ≤ Mu) (hMf : 0 ≤ Mf) (hM3 : 0 ≤ M3) (hS : 0 ≤ S)
    (hrα : rα ≤ 1) (hrα0 : 0 ≤ rα) (hσ0 : 0 ≤ σ) (hσ : rα * σ ≤ 4 * r) :
    C₁ * (Mu / r + cG * (Mu + Mf) + (c0 * M3 + c1 * S * σ) * rα) ≤
      1 / 2 * S + (C₁ * Mu / ε) * st⁻¹ + C₁ * (cG * (Mu + Mf) + c0 * M3) := by
  have hr0 : 0 < r := by rw [hr]; positivity
  have e1 : C₁ * (Mu / r) = (C₁ * Mu / ε) * st⁻¹ := by rw [hr]; field_simp
  have e2 : (c0 * M3 + c1 * S * σ) * rα ≤ c0 * M3 + c1 * S * (4 * r) := by
    calc (c0 * M3 + c1 * S * σ) * rα = c0 * M3 * rα + c1 * S * (rα * σ) := by ring
      _ ≤ c0 * M3 + c1 * S * (4 * r) :=
        add_le_add (mul_le_of_le_one_right (by positivity) hrα)
          (mul_le_mul_of_nonneg_left hσ (by positivity))
  have e3 : C₁ * c1 * (4 * r) ≤ 1 / 2 := by
    rw [hr]
    have h0 : 0 ≤ C₁ * c1 * ε := by positivity
    have := mul_le_mul hεc hst1 hst.le (by norm_num)
    calc C₁ * c1 * (4 * (ε * st)) = 4 * (C₁ * c1 * ε * st) := by ring
      _ ≤ 1 / 2 := by linarith
  have e4 : C₁ * (c1 * S * (4 * r)) ≤ 1 / 2 * S := by
    calc C₁ * (c1 * S * (4 * r)) = (C₁ * c1 * (4 * r)) * S := by ring
      _ ≤ 1 / 2 * S := mul_le_mul_of_nonneg_right e3 hS
  have e5 := mul_le_mul_of_nonneg_left e2 hC₁
  calc C₁ * (Mu / r + cG * (Mu + Mf) + (c0 * M3 + c1 * S * σ) * rα)
      = C₁ * (Mu / r) + C₁ * (cG * (Mu + Mf)) + C₁ * ((c0 * M3 + c1 * S * σ) * rα) := by ring
    _ ≤ (C₁ * Mu / ε) * st⁻¹ + C₁ * (cG * (Mu + Mf)) + (C₁ * (c0 * M3) + 1 / 2 * S) := by
        rw [e1]
        have : C₁ * (c0 * M3 + c1 * S * (4 * r)) = C₁ * (c0 * M3) + C₁ * (c1 * S * (4 * r)) := by ring
        linarith
    _ = _ := by ring

theorem phi34_arith {cA C₁ c0 cG ε Mu Mf M3 : ℝ} (hcA : 0 ≤ cA) (hC₁ : 0 ≤ C₁) (hc0 : 0 ≤ c0)
    (hcG : 0 ≤ cG) (hε : 0 < ε) (hMu : 0 ≤ Mu) (hMuM : Mu ≤ M3) (hMuMf : Mu + Mf ≤ M3)
    (hM3 : 0 ≤ M3) :
    cA * (C₁ * Mu / ε * 4 + C₁ * (cG * (Mu + Mf) + c0 * M3)) ≤
      cA * (4 * (C₁ / ε) + C₁ * (cG + c0)) * M3 := by
  have h1 : C₁ * Mu / ε * 4 = 4 * (C₁ / ε) * Mu := by ring
  have h2 : 4 * (C₁ / ε) * Mu ≤ 4 * (C₁ / ε) * M3 :=
    mul_le_mul_of_nonneg_left hMuM (by positivity)
  have h3 : C₁ * (cG * (Mu + Mf)) ≤ C₁ * (cG * M3) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMuMf hcG) hC₁
  have : C₁ * Mu / ε * 4 + C₁ * (cG * (Mu + Mf) + c0 * M3) ≤
      (4 * (C₁ / ε) + C₁ * (cG + c0)) * M3 := by
    have e : C₁ * (cG * (Mu + Mf) + c0 * M3) = C₁ * (cG * (Mu + Mf)) + C₁ * c0 * M3 := by ring
    have e' : (4 * (C₁ / ε) + C₁ * (cG + c0)) * M3 = 4 * (C₁ / ε) * M3 + C₁ * (cG * M3) +
      C₁ * c0 * M3 := by ring
    rw [e, e']; linarith
  calc cA * (C₁ * Mu / ε * 4 + C₁ * (cG * (Mu + Mf) + c0 * M3))
      ≤ cA * ((4 * (C₁ / ε) + C₁ * (cG + c0)) * M3) := mul_le_mul_of_nonneg_left this hcA
    _ = _ := by ring

theorem near_arith {C₁ c0 c1 cG C2 Mu Mf M3 q1 q2 σ : ℝ} (hC₁ : 0 ≤ C₁) (hc0 : 0 ≤ c0)
    (hc1 : 0 ≤ c1) (hcG : 0 ≤ cG) (hC2 : 0 ≤ C2) (hMu : 0 ≤ Mu) (hMf : 0 ≤ Mf) (hM3 : 0 ≤ M3)
    (hMuM : Mu ≤ M3) (hMuMf : Mu + Mf ≤ M3) (hq1 : q1 ≤ 64) (hq2 : q2 ≤ 8) (hq1' : 0 ≤ q1)
    (hq2' : 0 ≤ q2) (hσ : σ ≤ 1) (hσ0 : 0 ≤ σ) :
    C₁ * (Mu * q1 + cG * (Mu + Mf) * q2 + (c0 * M3 + c1 * (C2 * M3) * σ)) ≤
      C₁ * (64 + 8 * cG + c0 + c1 * C2) * M3 := by
  have a1 : Mu * q1 ≤ M3 * 64 := mul_le_mul hMuM hq1 hq1' hM3
  have a2 : cG * (Mu + Mf) * q2 ≤ (cG * M3) * 8 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hMuMf hcG) hq2 hq2' (by positivity)
  have a3 : c1 * (C2 * M3) * σ ≤ c1 * (C2 * M3) := mul_le_of_le_one_right (by positivity) hσ
  have : Mu * q1 + cG * (Mu + Mf) * q2 + (c0 * M3 + c1 * (C2 * M3) * σ) ≤
      (64 + 8 * cG + c0 + c1 * C2) * M3 := by
    have e : (64 + 8 * cG + c0 + c1 * C2) * M3 = M3 * 64 + (cG * M3) * 8 + c0 * M3 +
      c1 * (C2 * M3) := by ring
    rw [e]; linarith
  calc _ ≤ C₁ * ((64 + 8 * cG + c0 + c1 * C2) * M3) := mul_le_mul_of_nonneg_left this hC₁
    _ = _ := by ring


set_option maxHeartbeats 800000 in
/-- **Lemma (interior estimate for Dirac-type systems, generic form).**
Fix `0 < α < 1`, `0 < lam ≤ Lam`. There is `C` such that: if on `ball x₀ 1` the coefficient fields
`Aⱼ, Kᵢ` are `C¹` with `‖Aⱼ‖, ‖Kᵢ‖, ‖DAⱼ‖, ‖DKᵢ‖ ≤ Lam` and `α`-Hölder derivatives (constant
`Lam`), `KᵢAⱼ + KⱼAᵢ = 2gᵢⱼ Id` with `g` symmetric, `lam|ξ|² ≤ ξᵀgξ ≤ Lam|ξ|²`, the zeroth-order
coefficient `B` is bounded by `Lam` and `α`-Hölder (constant `Lam`), and `u` is `C¹` on a
neighbourhood of `closedBall x₀ 1` with `∑ⱼ Aⱼ∂ⱼu + Bu = f` on `ball x₀ 1`, `|u| ≤ Mu`,
`|f| ≤ Mf`, `f` `α`-Hölder (constant `Kf`), then on `ball x₀ (1/2)`:
`|Du| ≤ C(Mu + Mf + Kf)` and `Du` is `α`-Hölder with constant `C(Mu + Mf + Kf)`.
No smallness of the oscillation of the coefficients is needed (the principal part is scalar).
Proof: `dirac_weak_form` with `w = f - Bu`; `interior_schauder_diagonal_system_symm` on balls
`B_ρ(y) ⊂ B_1` (with `a = g`, `G` from `dirac_weak_form`, `f = 0`): the Hölder constant of `G`
involves `[u]_α ≤ 2ρ^{1-α} sup|Du|`, giving
`sup_{B_t}|Du| ≤ ½ sup_{B_s}|Du| + C(s-t)^{-1-α}(Mu + Mf + Kf)` after covering `B_t` by balls of
radius `∼(s-t)` and using interpolation; then `absorb_lemma`; the Hölder bound follows from the
Schauder estimate once `sup|Du|` is bounded. -/
theorem dirac_interior_estimate {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam : ℝ}
    (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Fin 7 → R7 → (VN →L[ℝ] WR)} {K : Fin 7 → R7 → (WR →L[ℝ] VN)}
      {g : R7 → Matrix (Fin 7) (Fin 7) ℝ} {B : R7 → (VN →L[ℝ] WR)} {u : R7 → VN} {f : R7 → WR}
      {x₀ : R7} {ρ' Mu Mf : ℝ} {Kf : ℝ≥0},
      1 < ρ' → ContDiffOn ℝ 1 u (ball x₀ ρ') →
      (∀ j, ContDiffOn ℝ 1 (A j) (ball x₀ 1)) → (∀ i, ContDiffOn ℝ 1 (K i) (ball x₀ 1)) →
      (∀ x ∈ ball x₀ 1, ∀ j, ‖A j x‖ ≤ Lam ∧ ‖K j x‖ ≤ Lam ∧
        ‖fderiv ℝ (A j) x‖ ≤ Lam ∧ ‖fderiv ℝ (K j) x‖ ≤ Lam) →
      (∀ j, HolderOnWith Lam.toNNReal α
          (fderiv ℝ (A j)) (ball x₀ 1)) →
      (∀ j, HolderOnWith Lam.toNNReal α (fderiv ℝ (K j)) (ball x₀ 1)) →
      (∀ x ∈ ball x₀ 1, ∀ i j, (K i x).comp (A j x) + (K j x).comp (A i x) =
        (2 * g x i j) • ContinuousLinearMap.id ℝ VN) →
      (∀ x ∈ ball x₀ 1, ∀ i j, g x i j = g x j i) →
      (∀ x ∈ ball x₀ 1, ∀ ξ : Fin 7 → ℝ,
        lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, g x i j * ξ i * ξ j ∧
          ∑ i, ∑ j, g x i j * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2) →
      (∀ x ∈ ball x₀ 1, ‖B x‖ ≤ Lam) → HolderOnWith Lam.toNNReal α B (ball x₀ 1) →
      (∀ x ∈ ball x₀ 1, ∑ j, A j x (pd u j x) + B x (u x) = f x) →
      (∀ x ∈ ball x₀ 1, ‖u x‖ ≤ Mu) → (∀ x ∈ ball x₀ 1, ‖f x‖ ≤ Mf) →
      HolderOnWith Kf α f (ball x₀ 1) →
      (∀ x ∈ ball x₀ (1 / 2), ‖fderiv ℝ u x‖ ≤ C * (Mu + Mf + Kf)) ∧
        HolderOnWith (C * (Mu + Mf + Kf)).toNNReal α (fderiv ℝ u) (ball x₀ (1 / 2)) := by
  classical
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    refine ⟨0, le_rfl, ?_⟩
    intro A K g B u f x₀ ρ' Mu Mf Kf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have h0 : ∀ x, fderiv ℝ u x = 0 := fun x => by
      refine ContinuousLinearMap.ext fun v => ?_; ext i; exact Fin.elim0 i
    refine ⟨fun x _ => by simp [h0], fun x _ y _ => ?_⟩
    simp [h0]
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  haveI : Nontrivial VN := inferInstance
  by_cases hLam : 0 ≤ Lam
  swap
  · refine ⟨0, le_rfl, ?_⟩
    intro A K g B u f x₀ ρ' Mu Mf Kf _ _ _ _ hb
    exfalso
    have := (hb x₀ (mem_ball_self one_pos) 0).1
    linarith [norm_nonneg (A 0 x₀)]
  have hα0 : (0 : ℝ) < α := by exact_mod_cast hα
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  obtain ⟨C₁, hC₁, Loc⟩ := dirac_local_step (N := N) (R := R) hα hα1 hlam hLam
  obtain ⟨cA, hcA, Abs⟩ := absorb_lemma (θ := 1 / 2) (β := 1) (by norm_num) (by norm_num) one_pos
  have hc0n : 0 ≤ Lam + 30 * Lam ^ 2 := by positivity
  have hc1n : 0 ≤ 15 * Lam ^ 2 := by positivity
  have hcGn : 0 ≤ Lam + 15 * Lam ^ 2 := by positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (8 * (1 + C₁ * (15 * Lam ^ 2))) := ⟨_, rfl⟩
  have hC1c1 : 0 ≤ C₁ * (15 * Lam ^ 2) := mul_nonneg hC₁ hc1n
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεc : C₁ * (15 * Lam ^ 2) * ε ≤ 1 / 8 := by
    rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hε8 : ε ≤ 1 / 8 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = cA * (4 * (C₁ / ε) + C₁ * ((Lam + 15 * Lam ^ 2) + (Lam + 30 * Lam ^ 2))) := ⟨_, rfl⟩
  have hC2n : 0 ≤ C2 := by rw [hC2]; positivity
  obtain ⟨C3, hC3⟩ : ∃ C3 : ℝ, C3 = C₁ * (64 + 8 * (Lam + 15 * Lam ^ 2) + (Lam + 30 * Lam ^ 2) + (15 * Lam ^ 2) * C2) := ⟨_, rfl⟩
  have hC3n : 0 ≤ C3 := by rw [hC3]; positivity
  refine ⟨max C2 (max C3 (16 * C2)), le_max_of_le_left hC2n, ?_⟩
  intro A K g B u f x₀ ρ' Mu Mf Kf hρ' hu hA hK hb hHA hHK hfac hgsym hell hB hHB heq hMu hMf hHf
  have hMu0 : 0 ≤ Mu := (norm_nonneg _).trans (hMu x₀ (mem_ball_self one_pos))
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf x₀ (mem_ball_self one_pos))
  have hKf0 : (0 : ℝ) ≤ Kf := Kf.2
  obtain ⟨M3, hM3⟩ : ∃ M3 : ℝ, M3 = Mu + Mf + Kf := ⟨_, rfl⟩
  have hM3n : 0 ≤ M3 := by rw [hM3]; positivity
  have hMuM : Mu ≤ M3 := by rw [hM3]; linarith
  have hMuMf : Mu + Mf ≤ M3 := by rw [hM3]; linarith
  have hLoc := fun (y : R7) (r S : ℝ) => @Loc A K g B u f x₀ ρ' Mu Mf Kf y r S hρ' hu hA hK hb hHA hHK
    hfac hgsym hell hB hHB heq hMu hMf hHf
  simp only [← hM3] at hLoc
  -- the sup function
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun t => sSup ((fun z => ‖fderiv ℝ u z‖) '' ball x₀ t) :=
    ⟨_, rfl⟩
  have hcont : ContinuousOn (fderiv ℝ u) (ball x₀ ρ') :=
    hu.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  obtain ⟨Cb, hCb⟩ := (isCompact_closedBall x₀ (1 : ℝ)).exists_bound_of_continuousOn
    (hcont.mono (closedBall_subset_ball hρ'))
  have hbdd : ∀ t, t ≤ 1 → BddAbove ((fun z => ‖fderiv ℝ u z‖) '' ball x₀ t) := fun t ht =>
    ⟨Cb, by rintro _ ⟨z, hz, rfl⟩; exact hCb z (ball_subset_closedBall (ball_subset_ball ht hz))⟩
  have hle : ∀ t, t ≤ 1 → ∀ z ∈ ball x₀ t, ‖fderiv ℝ u z‖ ≤ Φ t := fun t ht z hz => by
    rw [hΦ]; exact le_csSup (hbdd t ht) ⟨z, hz, rfl⟩
  have hΦle : ∀ t, t ≤ 1 → 0 < t → ∀ b, (∀ z ∈ ball x₀ t, ‖fderiv ℝ u z‖ ≤ b) → Φ t ≤ b :=
    fun t ht ht0 b hb' => by
      rw [hΦ]
      exact csSup_le ⟨_, x₀, mem_ball_self ht0, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hb' z hz)
  have hΦnn : ∀ t, t ≤ 1 → 0 < t → 0 ≤ Φ t := fun t ht ht0 =>
    (norm_nonneg _).trans (hle t ht x₀ (mem_ball_self ht0))
  -- recursion
  have hrec : ∀ t s, 3 / 4 ≤ t → t < s → s ≤ 1 →
      Φ t ≤ 1 / 2 * Φ s + (C₁ * Mu / ε) * (s - t) ^ (-(1 : ℝ)) +
        C₁ * ((Lam + 15 * Lam ^ 2) * (Mu + Mf) + (Lam + 30 * Lam ^ 2) * M3) := by
    intro t s ht hts hs1
    refine hΦle t (by linarith) (by linarith) _ fun y hy => ?_
    have hst : 0 < s - t := by linarith
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ε * (s - t) := ⟨_, rfl⟩
    have hr0 : 0 < r := by rw [hr]; positivity
    have hr8 : r ≤ 1 / 8 := by rw [hr]; nlinarith
    have hr4 : 4 * r ≤ (s - t) / 2 := by rw [hr]; nlinarith
    have hy' := mem_ball.1 hy
    have hsub : ball y (4 * r) ⊆ ball x₀ 1 := fun z hz => by
      have := mem_ball.1 hz
      have := dist_triangle z y x₀
      rw [mem_ball]; linarith
    have hSb : ∀ z ∈ ball y (2 * r), ‖fderiv ℝ u z‖ ≤ Φ s := fun z hz => by
      refine hle s hs1 z ?_
      have := mem_ball.1 hz
      have := dist_triangle z y x₀
      rw [mem_ball]; linarith
    have hS0 := hΦnn s hs1 (by linarith)
    obtain ⟨h1, -⟩ := hLoc y r (Φ s) hr0 hr8 hsub hS0 hSb
    have h2 := h1 y (mem_ball_self hr0)
    have hrα : r ^ (α : ℝ) ≤ 1 := Real.rpow_le_one hr0.le (by linarith) hα0.le
    have hσ := rpow_mul_rpow_le hα0.le hα1'.le hr0
    have hσ0 : 0 ≤ (4 * r) ^ (1 - (α : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hrαn : 0 ≤ r ^ (α : ℝ) := Real.rpow_nonneg hr0.le _
    have key := rec_arith (st := s - t) hC₁ hc0n hc1n hcGn hε0 hεc hr hst (by linarith) hMu0 hMf0
      hM3n hS0 hrα hrαn hσ0 hσ
    rw [Real.rpow_neg_one]
    exact h2.trans key
  -- absorption
  have hA0 : 0 ≤ C₁ * Mu / ε := by positivity
  have hB0 : 0 ≤ C₁ * ((Lam + 15 * Lam ^ 2) * (Mu + Mf) + (Lam + 30 * Lam ^ 2) * M3) := by positivity
  have hΦ34 : Φ (3 / 4) ≤ C2 * M3 := by
    have hab := Abs Φ (3 / 4) 1 (C₁ * Mu / ε) (C₁ * ((Lam + 15 * Lam ^ 2) * (Mu + Mf) + (Lam + 30 * Lam ^ 2) * M3)) (by norm_num) hA0 hB0
      (fun t ht => hΦnn t ht.2 (by linarith [ht.1]))
      ⟨Cb, by
        rintro _ ⟨t, ht, rfl⟩
        exact hΦle t ht.2 (by linarith [ht.1]) Cb fun z hz =>
          hCb z (ball_subset_closedBall (ball_subset_ball ht.2 hz))⟩
      (fun t s h1 h2 h3 => hrec t s h1 h2 h3)
    have h14 : ((1 : ℝ) - 3 / 4) ^ (-(1 : ℝ)) = 4 := by
      rw [Real.rpow_neg_one]; norm_num
    rw [h14] at hab
    refine hab.trans ?_
    rw [hC2]
    exact phi34_arith hcA hC₁ hc0n hcGn hε0 hMu0 hMuM hMuMf hM3n
  have hsup : ∀ x ∈ ball x₀ (3 / 4), ‖fderiv ℝ u x‖ ≤ C2 * M3 := fun x hx =>
    (hle (3 / 4) (by norm_num) x hx).trans hΦ34
  have hCM : 0 ≤ max C2 (max C3 (16 * C2)) * M3 :=
    mul_nonneg (le_max_of_le_left hC2n) hM3n
  have hb2 : C2 * M3 ≤ max C2 (max C3 (16 * C2)) * M3 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hM3n
  have hx34 : ∀ x ∈ ball x₀ (1 / 2), x ∈ ball x₀ (3 / 4) := fun x hx =>
    ball_subset_ball (by norm_num) hx
  refine ⟨fun x hx => (hsup x (hx34 x hx)).trans (hb2.trans (by rw [hM3])), ?_⟩
  refine SchauderAux.holderOnWith_of_dist_le fun x hx z hz => ?_
  rw [Real.coe_toNNReal _ (by rw [← hM3]; exact hCM), ← hM3, dist_eq_norm]
  have hx' := mem_ball.1 hx
  have hz' := mem_ball.1 hz
  have hdα : 0 ≤ dist x z ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  by_cases hd : dist x z < 1 / 8
  · have hsub : ball x (4 * (1 / 8 : ℝ)) ⊆ ball x₀ 1 := fun w hw => by
      have := mem_ball.1 hw
      have := dist_triangle w x x₀
      rw [mem_ball]; linarith
    have hSb : ∀ w ∈ ball x (2 * (1 / 8 : ℝ)), ‖fderiv ℝ u w‖ ≤ C2 * M3 := fun w hw => by
      refine (hsup w ?_)
      have := mem_ball.1 hw
      have := dist_triangle w x x₀
      rw [mem_ball]; linarith
    obtain ⟨-, h2⟩ := hLoc x (1 / 8) (C2 * M3) (by norm_num) le_rfl hsub (by positivity) hSb
    have h3 := h2 x (mem_ball_self (by norm_num)) z (by rw [mem_ball, dist_comm]; exact hd)
    refine h3.trans ?_
    have p1 : ((1 / 8 : ℝ)) ^ (-(1 + (α : ℝ))) ≤ 64 := by
      calc ((1 / 8 : ℝ)) ^ (-(1 + (α : ℝ))) ≤ (1 / 8 : ℝ) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ = 64 := by
            rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
              Real.rpow_natCast]; norm_num
    have p2 : ((1 / 8 : ℝ)) ^ (-(α : ℝ)) ≤ 8 := by
      calc ((1 / 8 : ℝ)) ^ (-(α : ℝ)) ≤ (1 / 8 : ℝ) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ = 8 := by rw [Real.rpow_neg_one]; norm_num
    have p3 : (4 * (1 / 8 : ℝ)) ^ (1 - (α : ℝ)) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    have p3' : 0 ≤ (4 * (1 / 8 : ℝ)) ^ (1 - (α : ℝ)) := Real.rpow_nonneg (by norm_num) _
    have q := near_arith (C2 := C2) hC₁ hc0n hc1n hcGn hC2n hMu0 hMf0 hM3n hMuM hMuMf p1 p2
      (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _) p3 p3'
    have hC3M : C3 * M3 ≤ max C2 (max C3 (16 * C2)) * M3 :=
      mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hM3n
    rw [← hC3] at q
    exact mul_le_mul_of_nonneg_right (q.trans hC3M) hdα
  · push_neg at hd
    have h1 : ‖fderiv ℝ u x - fderiv ℝ u z‖ ≤ 2 * (C2 * M3) :=
      (norm_sub_le _ _).trans (by linarith [hsup x (hx34 x hx), hsup z (hx34 z hz)])
    have h2 : (1 / 8 : ℝ) ≤ dist x z ^ (α : ℝ) := by
      calc (1 / 8 : ℝ) = (1 / 8 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ ≤ (1 / 8 : ℝ) ^ (α : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα1'.le
        _ ≤ dist x z ^ (α : ℝ) := Real.rpow_le_rpow (by norm_num) hd hα0.le
    have hC16 : 16 * C2 * M3 ≤ max C2 (max C3 (16 * C2)) * M3 :=
      mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hM3n
    have h0 : 0 ≤ C2 * M3 := mul_nonneg hC2n hM3n
    calc ‖fderiv ℝ u x - fderiv ℝ u z‖ ≤ 2 * (C2 * M3) := h1
      _ ≤ 16 * C2 * M3 * dist x z ^ (α : ℝ) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hC16 hdα

end Existence
end EinsteinSmallDiameter
