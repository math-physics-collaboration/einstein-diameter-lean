import EinsteinSmallDiameter.Existence.Operators
import EinsteinSmallDiameter.Existence.AbstractNonlinear

/-!
# The two-level interface of the existence theorem

Level 1 (this file): the existence of a smooth nearly parallel correction, for large index,
from an **analytic package** per member of the sequence. The package records the Banach spaces
(slice `X`, multipliers `V`, target `Y` with the `Y,K` norm), their link to forms
on `M`, the operators, and the inequalities that blocks U and L deliver:
the uniform estimate for three-forms + the reduced-operator assumption (through the corollary of
the uniform estimates: field `hcor`), the uniform estimate for the gauge pairs `(V,u)` (`hEg`), the Noether
bookkeeping of the a priori estimate (`hB`, `hBμ`, `hBP`, `hμ`, `hπμ`), the solvability hypothesis (`hsurj`), the Θ lemma
in weighted norms (`hNlip`), the multiplier bound from the identity lemma for positive three-forms (`hmult`), the weighted sup
bound (N3) (`hsup`), and the regularity lemma (`hreg`).

What is *not* faked: every field is a property the concrete construction must prove; none of them mentions the conclusion.
The gauge enters only through the choice of `X` (and so through `hcor`, `hsurj`, `hreg`):
both Route A and Route B instantiate this structure.

Level 2 (to do, block U): constructing the package from the assumptions (scales, …, torsion).

The top theorem `exists_nearlyParallelCorrection` is proved here from `abstract_cond`,
`G2Datum.T₁_add` and `exists_isPositive_add`.
-/

open Filter Metric
open scoped NNReal Topology Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The analytic package of one datum (see the module docstring). Constants are per member;
uniformity is expressed by the hypotheses of `exists_nearlyParallelCorrection`. -/
structure AnalyticPackage (D : G2Datum) where
  /-- The gauge slice of `C^{1,α}_δ` 3-forms (`X_𝒮`, or the slice of Route A). -/
  X : Type
  /-- Multiplier pairs `𝔙`. -/
  V : Type
  /-- The target `Y`, normed by `‖·‖_{Y,K}`. -/
  Y : Type
  /-- One-forms in `C^{0,α}_{δ;1}` (target of `𝔻`). -/
  W : Type
  [nX : NormedAddCommGroup X] [sX : NormedSpace ℝ X] [cX : CompleteSpace X]
  [nV : NormedAddCommGroup V] [sV : NormedSpace ℝ V] [cV : CompleteSpace V]
  [nY : NormedAddCommGroup Y] [sY : NormedSpace ℝ Y]
  [nW : NormedAddCommGroup W] [sW : NormedSpace ℝ W]
  /-- Inclusion of the slice into 3-forms. -/
  toForm : X →ₗ[ℝ] TauCeti.RoughForm 𝓘₇ D.M ℝ 3
  /-- Inclusion of `Y` into 4-forms. -/
  toForm4 : Y →ₗ[ℝ] TauCeti.RoughForm 𝓘₇ D.M ℝ 4
  /-- `P_φ` on the slice. -/
  P : X →L[ℝ] Y
  /-- The multiplier map `μ_φ`. -/
  μ : V →L[ℝ] Y
  /-- `τ₀⁻¹ B_φ(·)/vol`. -/
  B : Y →L[ℝ] W
  /-- `𝔻_φ`. -/
  𝔻 : V →L[ℝ] W
  /-- `|τ₀|⁻¹ π_K`. -/
  πK : Y →L[ℝ] EuclideanSpace ℝ (Fin 7)
  /-- `-τ₀ Q_φ` (meaningful on `closedBall 0 δ`). -/
  N : X → Y
  /-- `T₁(φ)` as an element of `Y`. -/
  e : Y
  /-- Radius of the ball where `N` is the remainder and is quadratic. -/
  δ : ℝ
  Ce : ℝ
  Cg : ℝ
  CB : ℝ
  Cμ : ℝ
  Ck : ℝ
  ε : ℝ
  θ : ℝ
  Lq : ℝ≥0
  Csup : ℝ
  hCe : 0 ≤ Ce
  hCg : 0 ≤ Cg
  hCB : 0 ≤ CB
  hCμ : 0 ≤ Cμ
  hCk : 0 ≤ Ck
  hCsup : 0 ≤ Csup
  /-- Links to the geometry (definitions of the concrete spaces). -/
  hP : ∀ η, toForm4 (P η) = D.P (toForm η)
  hN : ∀ η, ‖η‖ ≤ δ → toForm4 (N η) = -D.τ₀ • D.Q (toForm η)
  he : toForm4 e = D.T₁
  hC1 : ∀ η, TauCeti.IsSmoothForm 𝓘₇ 1 (toForm η)
  /-- Weighted sup bound `|η|_{g_φ} ≤ C W_δ ‖η‖_X` ((N3)). -/
  hsup : ∀ η x, formNorm (D.φ x) (toForm η x) ≤ Csup * ‖η‖
  hπK : ∀ f, ‖πK f‖ ≤ ‖f‖
  /-- The corollary of the uniform estimates (from the uniform estimate for three-forms = block U, the reduced-operator assumption; `corED_abstract`). -/
  hcor : ∀ η, ‖η‖ ≤ Ce * (‖P η‖ + ‖πK (P η)‖)
  /-- The uniform estimate for the gauge pairs `(V,u)` (block U). -/
  hEg : ∀ v, ‖v‖ ≤ Cg * ‖𝔻 v‖
  /-- Noether bookkeeping of the a priori estimate (the Noether identity, the Dirac lemma, (iv), the lemma on B and P). -/
  hB : ∀ f, ‖B f‖ ≤ CB * ‖f‖
  hBμ : ∀ v, ‖B (μ v) - 𝔻 v‖ ≤ ε * ‖v‖
  hBP : ∀ η, ‖B (P η)‖ ≤ ε * ‖η‖
  hμ : ∀ v, ‖μ v‖ ≤ Cμ * ‖v‖
  hπμ : ∀ v, ‖πK (μ v)‖ ≤ Ck * ‖v‖
  /-- The solvability hypothesis. -/
  hsurj : Function.Surjective (fun z : X × V => P z.1 - μ z.2)
  /-- The Θ lemma in weighted norms. -/
  hN0 : N 0 = 0
  hNlip : ∀ η ∈ closedBall (0 : X) δ, ∀ η' ∈ closedBall (0 : X) δ,
    ‖N η - N η'‖ ≤ Lq / 2 * (‖η‖ + ‖η'‖) * ‖η - η'‖
  /-- The multiplier bound at a solution (the identity lemma for positive three-forms). -/
  hmult : ∀ η v, e + (P η - μ v) + N η = 0 →
    ‖η‖ ≤ 2 * inverseConst Ce Cg CB Cμ Ck * ‖e‖ →
    ‖v‖ ≤ 2 * inverseConst Ce Cg CB Cμ Ck * ‖e‖ → ‖𝔻 v‖ ≤ θ * ‖v‖

attribute [instance] AnalyticPackage.nX AnalyticPackage.sX AnalyticPackage.cX
  AnalyticPackage.nV AnalyticPackage.sV AnalyticPackage.cV AnalyticPackage.nY
  AnalyticPackage.sY AnalyticPackage.nW AnalyticPackage.sW

namespace AnalyticPackage

variable {D : G2Datum} (A : AnalyticPackage D)

/-- The inverse bound `C₄` of the package. -/
noncomputable def C4 : ℝ := inverseConst A.Ce A.Cg A.CB A.Cμ A.Ck

/-- The smallness conditions under which the contraction runs (they hold for large index:
`ε, θ ≲ ε₂ W_δ → 0`, `‖e‖ ≲ ϑ → 0`, `L_q ≲ W_δ`, `δ ≳ W_δ⁻¹`, and `ϑ W_δ → 0`). -/
structure Small : Prop where
  small₁ : A.Cg * A.ε ≤ 1 / 2
  small₂ : 2 * A.Ce * (A.Cμ + A.Ck) * A.Cg * A.ε ≤ 1 / 2
  smallθ : A.Cg * A.θ < 1
  smallδ : 2 * A.C4 * ‖A.e‖ ≤ A.δ
  smallL : 2 * A.C4 ^ 2 * A.Lq * ‖A.e‖ < 1

/-- **Regularity hypothesis (the regularity lemma), with a universal threshold `c`:**
a slice element solving the nearly parallel equation with `|η|_{g_φ} ≤ c` is smooth. -/
def Regular (c : ℝ) : Prop :=
  ∀ η : A.X, (∀ x, atPoint (k := 4) (TauCeti.mextDeriv (fun y => D.φ y + A.toForm η y)) x =
      D.τ₀ • Theta (D.φ x + A.toForm η x)) →
    (∀ x, formNorm (D.φ x) (A.toForm η x) ≤ c) → TauCeti.IsSmoothForm 𝓘₇ ∞ (A.toForm η)

/-- **One member.** Under `Small`, there is `η` in the slice with
`‖η‖ ≤ 2C₄‖e‖`, `|η|_{g_φ} ≤ C_sup · 2C₄‖e‖` and `d(φ+η) = τ₀ Θ(φ+η)`. -/
theorem exists_solution (hs : A.Small) :
    ∃ η : A.X, (∀ x, formNorm (D.φ x) (A.toForm η x) ≤ A.Csup * (2 * A.C4 * ‖A.e‖)) ∧
      ∀ x, atPoint (k := 4) (TauCeti.mextDeriv (fun y => D.φ y + A.toForm η y)) x =
        D.τ₀ • Theta (D.φ x + A.toForm η x) := by
  obtain ⟨η, hη, heq⟩ := abstract_cond A.P A.μ A.B A.𝔻 A.πK A.hCe A.hCg A.hCB A.hCμ A.hCk
    A.hcor A.hEg A.hB A.hBμ A.hBP A.hμ A.hπμ hs.small₁ hs.small₂ A.hπK A.hsurj A.hN0 A.hNlip
    A.e hs.smallδ hs.smallL A.hmult hs.smallθ
  refine ⟨η, fun x => (A.hsup η x).trans ?_, fun x => ?_⟩
  · exact mul_le_mul_of_nonneg_left hη A.hCsup
  · have hηδ : ‖η‖ ≤ A.δ := hη.trans hs.smallδ
    have h0 := congrArg (fun f => A.toForm4 f x) heq
    simp only [map_add, map_zero, A.hP, A.hN η hηδ, A.he] at h0
    have h1 := D.T₁_add (A.toForm η) (A.hC1 η) x
    have h0' : D.T₁ x + D.P (A.toForm η) x + (-D.τ₀ • D.Q (A.toForm η)) x = 0 := h0
    have h2 : D.T₁ x + D.P (A.toForm η) x - D.τ₀ • D.Q (A.toForm η) x = 0 := by
      rw [← h0']
      simp only [Pi.smul_apply, sub_eq_add_neg]
      exact congrArg _ (neg_smul _ _).symm
    exact sub_eq_zero.mp (h1.trans h2)

end AnalyticPackage

/-- **Top statement of Level 1.** Let `D` be a sequence of data with an analytic
package `Pk i` for each member, such that eventually the smallness conditions hold, the bound
`C_sup · 2C₄‖e‖` (`C ϑ W_δ`) tends to `0`, and eventually the regularity lemma holds
with a fixed threshold `c > 0`. Then for large index there is a smooth nearly parallel correction
`φ + η` with `|η|_{g_φ} ≤ e i → 0`. This is the conditional existence theorem + the regularity lemma, in the
form used downstream (`IsNearlyParallelCorrection`). -/
theorem exists_nearlyParallelCorrection (D : ℕ → G2Datum) (Pk : ∀ i, AnalyticPackage (D i))
    (hsmall : ∀ᶠ i in atTop, (Pk i).Small)
    (hlim : Tendsto (fun i => (Pk i).Csup * (2 * (Pk i).C4 * ‖(Pk i).e‖)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hreg : ∀ᶠ i in atTop, (Pk i).Regular c) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∃ η, IsNearlyParallelCorrection (D i) (e i) η := by
  obtain ⟨c₀, hc₀, hpos⟩ := exists_isPositive_add
  refine ⟨fun i => (Pk i).Csup * (2 * (Pk i).C4 * ‖(Pk i).e‖), hlim, ?_⟩
  have hlt : ∀ᶠ i in atTop, (Pk i).Csup * (2 * (Pk i).C4 * ‖(Pk i).e‖) < min c₀ c :=
    hlim.eventually (gt_mem_nhds (lt_min hc₀ hc))
  filter_upwards [hsmall, hreg, hlt] with i hs hr hl
  obtain ⟨η, hsupη, heqη⟩ := (Pk i).exists_solution hs
  refine ⟨(Pk i).toForm η, hr η heqη (fun x => (hsupη x).trans (hl.le.trans (min_le_right _ _))),
    fun x => hpos _ _ ((D i).positive x) ((hsupη x).trans_lt (hl.trans_le (min_le_left _ _))),
    heqη, hsupη⟩

end Existence
end EinsteinSmallDiameter
