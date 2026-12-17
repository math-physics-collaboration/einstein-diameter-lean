import EinsteinSmallDiameter.Approx.CurvatureSmooth

/-!
# `gsigma_dform` and `curvF_closed`

Mathematics (derived by hand, `h23 : L₂ = L₃`; `a = E₄f`, `b = E₅f`, `E₄ = L₂⁻¹(∂₄+y³∂₆)`, `E₅ = L₃⁻¹(∂₅+…)`):
for `f` depending on `(y⁴,y⁵)` only, `d⋆_⊥df = (Δ_⊥f) e⁴⁵⁶ + 2m̃ df∧κ` with `Δ_⊥f = L₂⁻²∂₄²f + L₃⁻²∂₅²f`
(uses `d e⁵⁶ = 2m̃ e³⁴⁵`, `d e⁶⁴ = 2m̃ e²⁴⁵`), and `dκ = 0`, hence `d(−⋆_⊥df + 2m̃ fκ) = −(Δ_⊥f)e⁴⁵⁶`.
For the b-th summand: `d(GTerm b) = −Δ_⊥(χ_bℓ_b) e⁴⁵⁶` (uses `d𝖺 = ⋆_X dH^ch` (needs `∂_zH^ch(·,·,0)=0`, evenness of
`arrayPot`), `d𝖻 = ⋆_X dℓ − ⋆_⊥dℓ + 2m̃ℓκ`, `𝔥` harmonic, `Δℓ = 0`). Total: `dG_σ = −Δ_⊥(h̄_σ)e⁴⁵⁶`, `h̄_σ = 2ε·green1(baseUnit)`,
`Δ_⊥ h̄_σ = 2ε(−2π)/(4L₂²) = −πε/L₂² = −10m̃²`. Closedness at axis points `{ρ_b=0}`: by continuity (`gsigma_smoothOff`)
from the dense complement.
-/

open scoped ContDiff Manifold
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CD
open Construction Nil Assembly.Potentials

/-- Partial derivative `∂_j (f ∘ toE6⁻¹)` at `z`. -/
noncomputable def dirD (f : H → ℝ) (j : Fin 6) (z : E6) : ℝ :=
  fderiv ℝ (f ∘ toE6.symm) z (EuclideanSpace.single j (1 : ℝ))

/-- `Δ_⊥ f = L₂⁻²∂₄²f + L₃⁻²∂₅²f` (one-based indices `4,5` = Lean `3,4`), meaningful for `f = f(y⁴,y⁵)`. -/
noncomputable def lapT (P : Params) (f : H → ℝ) (y : H) : ℝ :=
  fderiv ℝ (fun w => dirD f 3 w) (toE6 y) (EuclideanSpace.single (3 : Fin 6) (1 : ℝ)) / P.L2 ^ 2 +
    fderiv ℝ (fun w => dirD f 4 w) (toE6 y) (EuclideanSpace.single (4 : Fin 6) (1 : ℝ)) / P.L3 ^ 2

/-- `f` depends on `(y⁴,y⁵)` only: `∂_j f = 0` for `j = y¹,y²,y³,y⁶`. -/
def IsBaseFn (f : H → ℝ) : Prop := ∀ (w : E6) (j : Fin 6), j ≠ 3 → j ≠ 4 → dirD f j w = 0

/-- `e^{abc} = e^a ∧ e^{bc}` at `y`. -/
noncomputable def e3 (P : Params) (y : H) (a b c : Fin 6) : E6 [⋀^Fin 3]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 2) (al1 (eLin P y a)) (e2 P y b c)

/-- `e⁴⁵⁶ = e⁴∧e⁵∧e⁶` (the same form as `e456` of `CurvatureClosed.lean`, which cannot be imported here). -/
noncomputable def e456' (P : Params) (y : H) : E6 [⋀^Fin 3]→L[ℝ] ℝ := e3 P y 3 4 5

/-- `⋆_X dH^ch` at `y` (as `starXdh` with `hCh` in place of `hArr`). -/
noncomputable def starXdhCh (P : Params) (mn : ℤ × ℤ) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  let X := Xarr P (2 * mn.1) (2 * mn.2) y
  let g := fderiv ℝ (hCh P) X
  let dX : Fin 3 → E6 →L[ℝ] ℝ := fun i ↦ dH (Xc P mn i) y
  g (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) • wedge2 (dX 1) (dX 2) +
    g (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) • wedge2 (dX 2) (dX 0) +
    g (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) • wedge2 (dX 0) (dX 1)

/-- Pull-back of a 3-form field on `H` by `ψ : H → H` (chart `toE6`). -/
noncomputable def pull3 (ψ : H → H) (G : H → E6 [⋀^Fin 3]→L[ℝ] ℝ) (y : H) : E6 [⋀^Fin 3]→L[ℝ] ℝ :=
  (G (ψ y)).compContinuousLinearMap (fderiv ℝ (toE6 ∘ ψ ∘ toE6.symm) (toE6 y))

/-- `ReΩ₀ = e⁴⁵⁶ + e²³⁶ − e¹²⁵ − e¹³⁴` (one-based indices; Lean `a-1`). -/
noncomputable def reO0 (P : Params) (y : H) : E6 [⋀^Fin 3]→L[ℝ] ℝ :=
  e3 P y 3 4 5 + e3 P y 1 2 5 - e3 P y 0 1 4 - e3 P y 0 2 3

/- (S1, `extDeriv_bulk`: proved in `CurvatureClosedAux5.lean`, namespace `Curv.CD`.) -/

/- (S2a, `extDeriv_aB`: proved as `extDeriv_aB_aux` in `CurvatureClosedAux7.lean`; re-declared as `extDeriv_aB` in `CurvatureClosedAux7b.lean`.) -/

/-- `⋆_X dℓ_b` at `y` (`ℓ_b = 2ε log(ρ_b/4L_T)`, `∂₄ℓ = 2εX⁴/ρ²`, `∂₅ℓ = 2εX⁵/ρ²`, `ρ² = (X⁴)²+(X⁵)²`). -/
noncomputable def starXdl (P : Params) (mn : ℤ × ℤ) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  let X := Xarr P (2 * mn.1) (2 * mn.2) y
  let dX : Fin 3 → E6 →L[ℝ] ℝ := fun i ↦ dH (Xc P mn i) y
  (2 * Scales.ε P * X 0 / (X 0 ^ 2 + X 1 ^ 2)) • wedge2 (dX 1) (dX 2) +
    (2 * Scales.ε P * X 1 / (X 0 ^ 2 + X 1 ^ 2)) • wedge2 (dX 2) (dX 0)

/- (S2b, `extDeriv_bB`: proved in `CurvatureClosedAux6.lean`, namespace `Curv.CD`.) -/

/- (S2c, `extDeriv_GTerm`: proved in `CurvatureClosedAux7b.lean`, namespace `Curv.CD`.) -/

/- (S3, `lapT_total`: proved in `CurvatureClosedAux1.lean`, namespace `Curv.CD`.) -/

/- (S4, `sum_pull_e456`: proved in `CurvatureClosedAux4c.lean`, namespace `Curv.CD`.) -/

end CD
end Curv
end Approx
end EinsteinSmallDiameter
