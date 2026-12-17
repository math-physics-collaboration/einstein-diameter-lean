import EinsteinSmallDiameter.Approx.ExtGammaExtJetAux5
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoef
import EinsteinSmallDiameter.Approx.BulkTorsionAlg

/-!
# `phiExt_d_jets`: definitions

Everything is written in the frame-normalised chart `ξ = (u, X)` of `NX` (`nxFramed`), with the pulled-back coframe
`α_a = chartCoframe P Fm n₀ a` (explicit and affine in `ξ`, `chartCoframe_apply`).

* `coM ξ : NX →L E7`, `v ↦ (0, α_0 v, …, α_5 v)`, and `stdPull S ξ = S ∘ coM ξ`: pull-back of a form of the standard
  frame of `BulkTorsion` (`e1s a.succ ↦ α_a`, so `J0s ↦ Ĵ₀`, `Vs ↦ V̂`, `starS`, `parS`, `chis` are available in the chart);
* `vD ξ c`: the explicit dual frame of `α` (`α_a(vD_b) = δ_ab`), `uF F ξ c = D(hRegChart F)(ξ)(vD c)`: the frame
  derivatives of the regular potentials;
* `mainD`, `crudeD`: the two groups of the Leibniz expansion of `d(nxFramed φ_ext)`;
* `Rb`, `Ro`, `Rf`, `Pa`, `chiP`, `mainR`: the regrouping of `mainD` after the exact `O(m̃)` cancellation
  (`(⋆^F_⊥u)∧J₀ = u_⊥∧χ_F`, `BulkTorsion.bt_n2`), each group manifestly of size `m̃ ε log(1/ε)`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

/-- The wide tube `|X| < 3L_T/8`. -/
abbrev tube (P : Params) : Set NX := {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8}

/-- Jet bound on the chart region: smooth on the wide tube, and `‖D^m f(ξ)‖ ≤ B L_T^{-m}` for `m ≤ k`,
`|u| ≤ L_T`, `|X| ≤ 9L_T/32`. -/
def JetB {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Params) (k : ℕ) (f : NX → E) (B : ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (tube P) ∧ ∀ m ≤ k, ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
    ‖iteratedFDeriv ℝ m f ξ‖ ≤ B * P.LT ^ (-(m : ℤ))

/-- Index of a family in the `Fin 4` numbering of `BulkTorsion` (inverse of `BulkTorsion.famOf`). -/
def fidx : Fam → Fin 4
  | Fam.F0 => 0
  | Fam.F3 => 1
  | Fam.F1 => 2
  | Fam.F2 => 3

/-- The coframe map `v ↦ (0, α_0 v, …, α_5 v)` into the standard `ℝ⁷` (index `0` = the circle direction, unused). -/
noncomputable def coM (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) : NX →L[ℝ] E7 :=
  ∑ a : Fin 6, (chartCoframe P Fm n₀ a ξ).smulRight (E7.e a.succ)

/-- Pull-back of a standard form by the coframe map. -/
noncomputable def stdPull (P : Params) (Fm : Fam) (n₀ : E3) {k : ℕ} (S : Existence.Alt k) (ξ : NX) :
    NX [⋀^Fin k]→L[ℝ] ℝ :=
  S.compContinuousLinearMap (coM P Fm n₀ ξ)

/-- The dual frame of `cfE` (family `F0`), explicitly: `cfE(v0 p) = e_p`. -/
noncomputable def v0 (P : Params) (ξ : NX) : Fin 6 → NX
  | 0 => (EuclideanSpace.single 0 1, 0)
  | 1 => (EuclideanSpace.single 1 1, (-2 * Scales.mt P * ξ.2 1) • EuclideanSpace.single 2 1)
  | 2 => ((2 * Scales.mt P * ξ.1 1) • EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1,
          (-2 * Scales.mt P * ξ.2 0) • EuclideanSpace.single 2 1)
  | 3 => (0, EuclideanSpace.single 0 1)
  | 4 => ((2 * Scales.mt P * ξ.2 0) • EuclideanSpace.single 0 1, EuclideanSpace.single 1 1)
  | 5 => (0, EuclideanSpace.single 2 1)

/-- The dual frame of `α = chartCoframe P Fm n₀` (independent of `n₀`): `vD c = psiSign Fm c • v0 (psiPerm Fm c)`. -/
noncomputable def vD (P : Params) (Fm : Fam) (ξ : NX) (c : Fin 6) : NX :=
  BulkTorsion.psiSign Fm c • v0 P ξ (BulkTorsion.psiPerm Fm c)

/-- `½ Σ_{i,j} c_{ij} α_i∧α_j` (the shape of `nxFramed_gaugeG_expand`). -/
noncomputable def form2 (P : Params) (Fm : Fam) (n₀ : E3) (c : Fin 6 → Fin 6 → NX → ℝ) (ξ : NX) :
    NX [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6, ((1 / 2 : ℝ) * c i j ξ) •
    wedgeNX (chartCoframe P Fm n₀ i ξ) (chartCoframe P Fm n₀ j ξ)

/-- `a = nxFramed (Ah − θ_lin)`. -/
noncomputable def aF (P : Params) (Ah : NX → (NX →L[ℝ] ℝ)) (n₀ : E3) (ξ : NX) : NX [⋀^Fin 1]→L[ℝ] ℝ :=
  nxFramed P n₀ (fun p => ExtJet.ofS (Ah p) - thetaLinNX P p) ξ

/-- `Ĵ₀ = nxFramed (chartF^*J₀)`. -/
noncomputable def Jp (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) : NX [⋀^Fin 2]→L[ℝ] ℝ :=
  nxFramed P n₀ (nxPullB P Fm (baseJ0 P)) ξ

/-- `V̂_F = nxFramed (chartF^*V_F)`. -/
noncomputable def Vp (P : Params) (Fm : Fam) (n₀ : E3) (F : Fam) (ξ : NX) : NX [⋀^Fin 3]→L[ℝ] ℝ :=
  nxFramed P n₀ (nxPullB P Fm (baseV P F)) ξ

/-- `s_F = c_F∘chartF − w_F` in the frame-normalised chart (`= Σ_{F'≠F} hRegChart`, `ExtJet.sF_eq`). -/
noncomputable def sF (P : Params) (Fm : Fam) (n₀ : E3) (F : Fam) (ξ : NX) : ℝ :=
  cF P F (chartF P Fm (nxPt P n₀ ξ).1 (nxPt P n₀ ξ).2) - wA P Fm F (nxPt P n₀ ξ).2

/-- Frame derivatives `E_c(hRegChart F)` of the regular potential of the family `F` along the dual frame. -/
noncomputable def uF (P : Params) (Fm : Fam) (n₀ : E3) (F : Fam) (ξ : NX) : Fin 6 → ℝ :=
  fun c => fderiv ℝ (hRegChart P Fm F n₀) ξ (vD P Fm ξ c)

/-- `dθ̂_lin` (framed). -/
noncomputable def dTh (P : Params) (n₀ : E3) (ξ : NX) : NX [⋀^Fin 2]→L[ℝ] ℝ :=
  (extDeriv (nxFramed P n₀ (thetaLinNX P)) ξ : NX [⋀^Fin (1 + 1)]→L[ℝ] ℝ)

/-- **The bracket of the external-part lemma** (each of its two groups is `O(m̃)`):
`(G_ext − dθ_lin)∧Ĵ₀ + Σ_F (Σ_{F'≠F} d hRegChart F')∧V̂_F`, with `G_ext = form2 frameCoef` (`nxFramed_gaugeG_expand`). -/
noncomputable def mainD (P : Params) (Fm : Fam) (a b : ℝ) (n₀ : E3) (ξ : NX) : NX [⋀^Fin 4]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.wedge (k := 2) (l := 2)
      (form2 P Fm n₀ (fun i j η => frameCoef P Fm a b i j (psiHat P Fm n₀ η)) ξ - dTh P n₀ ξ)
      (Jp P Fm n₀ ξ) : NX [⋀^Fin (2 + 2)]→L[ℝ] ℝ) +
    ∑ F ∈ Curv.CM.S4, (ContinuousAlternatingMap.wedge (k := 1) (l := 3)
      (∑ F' ∈ Curv.CM.S4.erase F, ExtJet.ofS (fderiv ℝ (hRegChart P Fm F' n₀) ξ)) (Vp P Fm n₀ F ξ) :
        NX [⋀^Fin (1 + 3)]→L[ℝ] ℝ)

/-- **The crude terms** `−a∧dĴ₀ + Σ_F s_F dV̂_F` (`|a| ≲ ε`, `|s_F| ≲ ε log(1/ε)`, `|dĴ₀|, |dV̂_F| ≲ m̃`). -/
noncomputable def crudeD (P : Params) (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)) (n₀ : E3) (ξ : NX) :
    NX [⋀^Fin 4]→L[ℝ] ℝ :=
  -(ContinuousAlternatingMap.wedge (k := 1) (l := 3) (aF P Ah n₀ ξ)
      (extDeriv (Jp P Fm n₀) ξ : NX [⋀^Fin (2 + 1)]→L[ℝ] ℝ) : NX [⋀^Fin (1 + 3)]→L[ℝ] ℝ) +
    ∑ F ∈ Curv.CM.S4, sF P Fm n₀ F ξ • (extDeriv (Vp P Fm n₀ F) ξ : NX [⋀^Fin (3 + 1)]→L[ℝ] ℝ)

/-- Base residual `(F₀ − ω) − dθ̂_lin` (the `F₀` parts cancel exactly; what is left is `−ω − G_A^{(2)} = O(m̃ε)`). -/
noncomputable def Rb (P : Params) (Fm : Fam) (a b : ℝ) (n₀ : E3) (ξ : NX) : NX [⋀^Fin 2]→L[ℝ] ℝ :=
  form2 P Fm n₀ (fun i j η => baseCoef P a b i j (psiHat P Fm n₀ η)) ξ - dTh P n₀ ξ

/-- Own-family residual `G_own + ⋆^{Fm}_⊥ d hRegChart Fm` (`= 2m̃h̄κ − (⋆_X − ⋆_⊥)d hreg`). -/
noncomputable def Ro (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) : NX [⋀^Fin 2]→L[ℝ] ℝ :=
  form2 P Fm n₀ (fun i j η => ownCoef P Fm i j (psiHat P Fm n₀ η)) ξ +
    stdPull P Fm n₀ (BulkTorsion.starS (fidx Fm) (uF P Fm n₀ Fm ξ)) ξ

/-- Residual of another family `F ≠ Fm`: `G_F + ⋆^F_⊥ d h_F` (`= ± Rform(Θ̂)`: `2m̃h̄κ + blkMain + blkTail`). -/
noncomputable def Rf (P : Params) (Fm : Fam) (n₀ : E3) (F : Fam) (ξ : NX) : NX [⋀^Fin 2]→L[ℝ] ℝ :=
  form2 P Fm n₀ (fun i j η => otherCoef P F i j (psiHat P Fm n₀ η)) ξ +
    stdPull P Fm n₀ (BulkTorsion.starS (fidx F) (uF P Fm n₀ F ξ)) ξ

/-- Parallel part `(d hRegChart F)_∥` of the family `F`. -/
noncomputable def Pa (P : Params) (Fm : Fam) (n₀ : E3) (F : Fam) (ξ : NX) : NX [⋀^Fin 1]→L[ℝ] ℝ :=
  stdPull P Fm n₀ (BulkTorsion.parS (fidx F) (uF P Fm n₀ F ξ)) ξ

/-- `χ̂_F = Σ_{F'≠F} V̂_{F'}`. -/
noncomputable def chiP (P : Params) (Fm : Fam) (n₀ : E3) (F : Fam) (ξ : NX) : NX [⋀^Fin 3]→L[ℝ] ℝ :=
  stdPull P Fm n₀ (BulkTorsion.chis (fidx F)) ξ

/-- **The bracket after the cancellation**: `(Rb + Ro + Σ_{F≠Fm} Rf_F)∧Ĵ₀ + Σ_F Pa_F∧χ̂_F`. -/
noncomputable def mainR (P : Params) (Fm : Fam) (a b : ℝ) (n₀ : E3) (ξ : NX) : NX [⋀^Fin 4]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.wedge (k := 2) (l := 2)
      (Rb P Fm a b n₀ ξ + Ro P Fm n₀ ξ + ∑ F ∈ Curv.CM.S4.erase Fm, Rf P Fm n₀ F ξ) (Jp P Fm n₀ ξ) :
        NX [⋀^Fin (2 + 2)]→L[ℝ] ℝ) +
    ∑ F ∈ Curv.CM.S4, (ContinuousAlternatingMap.wedge (k := 1) (l := 3) (Pa P Fm n₀ F ξ) (chiP P Fm n₀ F ξ) :
      NX [⋀^Fin (1 + 3)]→L[ℝ] ℝ)

end DJet
end Approx
end EinsteinSmallDiameter
