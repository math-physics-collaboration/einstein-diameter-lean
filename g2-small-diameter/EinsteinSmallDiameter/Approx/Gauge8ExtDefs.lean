import EinsteinSmallDiameter.Approx.GlocBound6
import EinsteinSmallDiameter.Approx.ExtGammaDefsU
import EinsteinSmallDiameter.Approx.Gauge8ExtAux1

/-!
# `exists_gaugeExt`: definitions of `G_ext` and `A_ext`

Radial gauge lemma: `G_ext := F − dθ_A` is smooth on the wide tube `𝒯(L_T/2)` and `A_ext = K(G_ext)`.
In Lean: `G = chartF^*I.F + 2g_sΩ` on the punctured wide tube `0 < |X| < 3L_T/8`, and this
equals the smooth form `chartF^*(G_loc − ω)` (`curvAt_eq_GlocP`: the singular term `−2g_s X_p^*Ω` of `curvAt` cancels
`2g_sΩ`). So we DEFINE `G := chartF^*(G_loc − ω)` (smooth on the whole wide tube, `contDiffAt_GlocP`) and
`Ah := K(G)` on the wide tube, `0` outside.

The definitions live in this file (not in `Gauge8ExtSkel.lean`) because the lemmas need them.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

open Construction Construction.PrequantumCert Nil EndDefs

/-- The `ω`-correction of the bundle curvature in the coordinates `E6`: the constant 2-form
`2(2πg_s a dy²∧dy⁴ + 2πg_s b dy³∧dy⁵)` (`HasPaperCurvature`: `I.F = F − 2(2πg_s a η²⁴ + 2πg_s b η³⁵)`; the coordinate
indices of `y², y⁴, y³, y⁵` are `1, 3, 2, 4`, as in `IsEta24`, `IsEta35`). -/
noncomputable def omegaAB (P : Params) (a b : ℝ) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  (2 * (2 * Real.pi * P.gs * a)) •
      Curv.wedge2 (EuclideanSpace.proj (1 : Fin 6)) (EuclideanSpace.proj (3 : Fin 6)) +
    (2 * (2 * Real.pi * P.gs * b)) •
      Curv.wedge2 (EuclideanSpace.proj (2 : Fin 6)) (EuclideanSpace.proj (4 : Fin 6))

/-- **`G_ext` in the product chart `(n, X)` of the base plane of `Fm`** (`G_ext = F − dθ_A`):
the pull-back by `chartF` of `G_loc − ω`, where `G_loc = GlocP P (basePlane Fm)` is the regularised local curvature
(own family without its monopole singularity, the other three families, `F₀`). Smooth on `|X| < 3L_T/8`. -/
noncomputable def gaugeG (P : Params) (Fm : Fam) (a b : ℝ) (p : NX) : NX [⋀^Fin 2]→L[ℝ] ℝ :=
  (Curv.CM.GlocP P (BulkTorsion.basePlane Fm) (npd6C P Fm p) - omegaAB P a b).compContinuousLinearMap
    (fderiv ℝ (npd6C P Fm) p)

/-- **`A_ext = K(G_ext)`** on the wide tube `|X| < 3L_T/8`, extended by `0` outside (so that it is
odd for all points, `GaugeExt.odd`). Converted from a `1`-form `NX [⋀^Fin 1]→L[ℝ] ℝ` to a linear form. -/
noncomputable def gaugeAh (P : Params) (Fm : Fam) (a b : ℝ) (p : NX) : NX →L[ℝ] ℝ := by
  classical
  exact if ‖p.2‖ < 3 * P.LT / 8 then
    (ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1)).symm (endRadialK (gaugeG P Fm a b) p)
  else 0

/-- The same field as `ExtGammaLeaves.curvE` (the curvature `I.F` as a field of 2-covectors on `H`, `0` on the planes);
restated here because `ExtGammaLeaves.lean` imports this development. Equal to `curvE I` by definition. -/
noncomputable def gCurvE (I : ConstructionInput) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ := by
  classical
  exact if h : y ∈ HcircOpens then (I.F.val ⟨y, h⟩ : E6 [⋀^Fin 2]→L[ℝ] ℝ) else 0

/-- The curvature clause of `HasPaperCurvature` for fixed coefficients `a, b`. -/
def CurvAB (I : ConstructionInput) (a b : ℝ) : Prop :=
  ∃ ω₂₄ ω₃₅ : Form2, IsEta24 ω₂₄ ∧ IsEta35 ω₃₅ ∧ |a| ≤ 1 / 8 ∧ |b| ≤ 1 / 8 ∧
    I.F = curvF I.P - (2 : ℝ) • ((2 * Real.pi * I.P.gs * a) • ω₂₄ + (2 * Real.pi * I.P.gs * b) • ω₃₅)

/-- The statement of `ExtGammaLeaves.endRadialK_framed_jets j` (lemma K2, in
`EndRadialKAux*.lean`), as a proposition, so that this development can use it without importing `ExtGammaLeaves`. -/
def EndRadialKJets (j : ℕ) : Prop :=
  ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ (P : Params) (n₀ : E3) {k : ℕ}
    (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (B L ρ : ℝ), 0 < ρ → ρ ≤ L →
    ContDiffOn ℝ j om {p : NX | ‖p.2‖ < 4 * ρ / 3} →
    (∀ i ≤ j, ∀ p : NX, ‖p.1‖ ≤ L → ‖p.2‖ ≤ ρ → ‖iteratedFDeriv ℝ i (nxFramed P n₀ om) p‖ ≤ B * L ^ (-(i : ℤ))) →
    ∀ i ≤ j, ∀ p : NX, ‖p.1‖ ≤ L → ‖p.2‖ ≤ ρ →
      ‖iteratedFDeriv ℝ i (nxFramed P n₀ (endRadialK om)) p‖ ≤ Cj * B * L ^ (1 - (i : ℤ))

/-! ### Objects of the jets route -/

/-- The frame-normalised chart `Ψ̂ = chartF ∘ nxPt n₀ : NX → E6`, `(u, X) ↦ chartF(n₀·Λ⁻¹u, X)`. -/
noncomputable def psiHat (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) : E6 := npd6C P Fm (nxPt P n₀ ξ)

/-- The pulled-back coframe `Ψ̂^*e^{i+1}` at `ξ`, a linear form on `NX` (the product-frame lemma in frame-normalised
coordinates: `λ`-coordinates `u` plus `m̃X dX` corrections; polynomial of degree `≤ 1` in `ξ`, independent of `n₀`). -/
noncomputable def chartCoframe (P : Params) (Fm : Fam) (n₀ : E3) (i : Fin 6) (ξ : NX) : NX →L[ℝ] ℝ :=
  (Curv.eLin P (toE6.symm (psiHat P Fm n₀ ξ)) i).comp (fderiv ℝ (psiHat P Fm n₀) ξ)

/-- The frame components `(G_loc − ω)(E_i, E_j)` at the point `z` of `E6` (frame `Xf P i z` of `H`). -/
noncomputable def frameCoef (P : Params) (Fm : Fam) (a b : ℝ) (i j : Fin 6) (z : E6) : ℝ :=
  (Curv.CM.GlocP P (BulkTorsion.basePlane Fm) z - omegaAB P a b) ![BulkTorsion.Xf P i z, BulkTorsion.Xf P j z]

/-- `α ∧ β` for two linear forms on `NX`, as an alternating 2-form (`(α∧β)(v,w) = α v β w − α w β v`). -/
noncomputable def wedgeNX (α β : NX →L[ℝ] ℝ) : NX [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 1)
    (ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) α)
    (ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) β)

end GaugeExtX
end Approx
end EinsteinSmallDiameter
