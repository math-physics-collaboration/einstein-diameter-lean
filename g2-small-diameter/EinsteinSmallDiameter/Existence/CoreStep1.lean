import EinsteinSmallDiameter.Existence.CoreVector
import EinsteinSmallDiameter.Existence.CoreFrame
import EinsteinSmallDiameter.Existence.CoreStep1Aux
import EinsteinSmallDiameter.Existence.CoreStep1Aux2
import EinsteinSmallDiameter.Existence.CoreStep1Aux4
import EinsteinSmallDiameter.Existence.CoreStep1AuxB7

/-!
# Decomposition of the scalar parts of Step 1 (`f`) and of the core Liouville proposition for gauge pairs (`u`)

The lemmas
`fN_codiff_zero'` and `u_codiff_zero'` are `CoreStep1Harm.fN_codiff_zero'` and `CoreStep1U.u_codiff_zero'`;
`fN_regular_prodHarmonic'` and `corevector_u_prodHarmonic'` are in
`CoreStep1Top.lean`, which `CoreLiouville` imports.

Lemmas of this file: `phiN_smooth`, `phiN_closed`, `ThetaN_closed` (torsion-freeness of `φ_N`),
`codiff1_d_eq_neg_prodLaplacian` (the Laplacian of `g_{φ_N}` on functions is the product Laplacian),
`fN_smooth` (all from the `CoreStep1Aux*` files).
-/

open scoped ContDiff Manifold Topology
open Set

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1

open Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

/-- **Lemma.** `φ_N` is smooth. Proof: `dxN` is `d` of a smooth function
(`TauCeti.mextDeriv` of `RoughForm.ofFunction`, smooth); `WN` is the pull-back of the smooth `Wᵢ` by
the smooth `Prod.snd`; wedges and sums of smooth forms are smooth (Tau Ceti
`IsSmoothForm.wedge`-type lemmas). -/
theorem phiN_smooth : TauCeti.IsSmoothForm 𝓘₇ ∞ (phiN Y) :=
  CoreStep1Aux.phiN_smooth' Y

/-- **Lemma.** `dφ_N = 0`. Proof: `d(dxⁱ) = 0` (`d ∘ d = 0`), `dWᵢ = 0` (pull-back of
`AH.W_closed`, `TauCeti.mpullback_mextDeriv`), Leibniz rule for the wedge (Tau Ceti
`mextDeriv_wedge`-type lemma). Alternatively by `CoreProduct.contractX_mextDeriv` and
`mextDeriv_sliceY`: every component of `dφ_N` is a `∂ₓ` (zero: `φ_N` does not depend on `x` in these
charts) or a `d_Y` of `1` or `Wᵢ`. -/
theorem phiN_closed (p : E3 × Y.ah.Y) : atPoint (k := 4) (TauCeti.mextDeriv (phiN Y)) p = 0 :=
  CoreStep1Aux.phiN_closed' Y p

/-- **Lemma.** `dψ_N = 0`, `ψ_N = Θ(φ_N) = vol_Y + Σ dx^{jk} ∧ Wᵢ` (table of `CoreFrame`). Proof: `CoreFrame.Theta_phiN` and the table identify `Θ ∘ φ_N` with
`vol_Y` pulled back by `Prod.snd` plus `Σ dx^{jk} ∧ Wᵢ` (pointwise, at each `p`, via the adapted
frame — the identification is frame-free); `vol_Y` is a top form on `Y` (closed), `dWᵢ = 0`. -/
theorem ThetaN_closed (p : E3 × Y.ah.Y) :
    atPoint (k := 5) (TauCeti.mextDeriv (fun q => Theta (phiN Y q))) p = 0 :=
  CoreStep1Aux2.ThetaN_closed' Y p

/-- **Lemma.** For a smooth function `f` on `ℝ³ × Y`, `d*df = −Δ_N f` and `Δ_N` is the
product Laplacian: `codiff1 φ_N (df) = −prodLaplacian f`.
Proof: `CoreFrame.starφ_phiN` (star = product star, table of `CoreFrame`); `∗df` in components;
`d∗df` by `CoreProduct.contractX_mextDeriv` / `mextDeriv_sliceY`; the `ℝ³` part gives
`∑∂ᵢ²f`, the `Y` part `∗_Y d_Y ∗_Y d_Y f(x,·) = −Δ_Y f(x,·)` (Tau Ceti: `laplaceBeltrami` equals
`−d*d` on functions, `TauCeti.SmoothForm.codifferential` and `laplaceBeltrami` relation —
search `codifferential_mextDeriv_ofFunction`/`laplaceBeltrami_eq_neg_codifferential`). -/
theorem codiff1_d_eq_neg_prodLaplacian {f : E3 × Y.ah.Y → ℝ} (hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f)
    (x : E3) (y : Y.ah.Y) :
    codiff1 (phiN Y) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ f)) (x, y) =
      -prodLaplacian Y (fun x y => f (x, y)) x y :=
  CoreStep1AuxB.codiff1_prod Y hf x y

/-- **Lemma.** For a smooth 3-form `η`, `f = ⟨η, φ_N⟩/7` is a smooth function.
Proof: `CoreFrame.transport_phiN` + `phiN_eq_pullAlt_adaptedMap`: `fN η p = altInner3 (Ξ_p⁻¹^*η) φ₀/7`
is the `g_{φ_N}`-inner product of `η` and `φ_N`; in the chart at `p` the metric of `φ_N` is the
smooth product metric (`Construction.e37`, the smooth Riemannian metric of `Y`), so `fN` is a
smooth combination of the chart coefficients of `η`, `φ_N` and the inverse metric. -/
theorem fN_smooth {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ (CoreKernel.fN Y η) :=
  CoreStep1Aux4.fN_smooth' Y hη

end CoreStep1
end Existence
end EinsteinSmallDiameter
