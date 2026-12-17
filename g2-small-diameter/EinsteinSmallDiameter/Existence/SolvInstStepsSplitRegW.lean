import EinsteinSmallDiameter.Existence.SolvInstStepsSplitReg
import EinsteinSmallDiameter.Existence.SolvInstDiracGardAux2
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRegWK2
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRegWK3
import EinsteinSmallDiameter.Existence.SolvInstRegWAux1
import EinsteinSmallDiameter.Existence.SolvInstRegWAux4
import EinsteinSmallDiameter.Existence.SolvInstDiracAdjAux7

/-!
# Linear split, part R': the regularity statements at the order Gårding and duality need

The predicates `DiracReg`, `DReg`, `DTReg` of `SolvInstStepsSplitReg.lean` take the unknown already
in `H¹` and lift `Hᵏ → H^{k+1}`; at `k = 0` their conclusion is trivial. They remain true and are
used for bootstraps (`dirac1_ker`, `reg_v_step`, `reg_eta_step`), but they do not give

* the **Gårding inequalities** at order 0 (needed by `step1_v`, `step1_eta`, `isFredholm_dirac`):
  stated here directly, as `gmap_garding` is: `DiracGard`, `DGard`;
* regularity **from `L²` of weak solutions** of the formal adjoint (cokernel of `Q_s`, maximality of
  the symmetric part in `index_nonneg_dirac1`): `DiracAdjReg`;
* regularity **from `L²` of weak solutions** of `𝒟` (Step 3, `step3_reg`): `dRegW`.

The weak formulations are by transposition against smooth forms with the `L²_φ` products of
`SolvInstL2Forms.lean`; weak `d` is defined with formal codifferentials (`IsCodiffK`, the
degree-generic form of `IsCodiff` of `SolvInstStepsSplit3.lean`), so no sign convention for `d*`
enters a statement. Uniformity: the Gårding constants depend on `D`, `O`, `s`; the smallness
constant `c` is universal. Uniformity in `s ∈ [0,1]` is NOT asked: it follows from the per-`s`
inequality by perturbation (`O.dirac` is affine in `s`, `continuous_dirac`) and compactness of
`[0,1]`, and `Solv.index_nonneg_of_path_of_symmetric` needs only Fredholmness for each `s`.

Every lemma below is TRUE: each is elliptic
regularity for a first-order system with injective (Dirac: bijective) principal symbol, from an
arbitrary distribution (`RegAux.regularity_transfer`, `backSq3_abs`, `backSqPair_abs`), and the
Gårding inequality is the closed-graph consequence (`Elliptic.exists_norm_le_of_regularity`, model
`SolvOpsAux.gmap_garding_main'`).
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

/-- The inclusion `H¹(TM) × H¹ → H⁰(TM) × H⁰` of Dirac pairs. -/
noncomputable def inclDirac (D : SevenManifold) :
    HVF D 1 × HF D 0 1 →L[ℝ] HVF D 0 × HF D 0 0 :=
  ((vecSCP D).inclusion (by norm_num : (0 : ℝ) ≤ 1)).prodMap
    ((formSCP D 0).inclusion (by norm_num : (0 : ℝ) ≤ 1))

variable {D : G2Datum} (O : SolvOps D)

/-- **Gårding inequality for `Q_s = (𝔻⁽ˢ⁾, d*)`:** `‖v‖_{H¹} ≤ C(‖Q_s v‖_{L²} + ‖v‖_{L²})`. -/
def DiracGard (s : ℝ) : Prop :=
  ∃ C : ℝ, ∀ v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1,
    ‖v‖ ≤ C * (‖O.dirac s v‖ + ‖inclDirac D.toSevenManifold v‖)

/-- **Ellipticity lemma for `𝔻^(t)`, (I3).** Universal `c > 0`: under `|T₁| ≤ c|τ₀|` every `Q_s`,
`s ∈ [0,1]`, satisfies Gårding. Proof plan: the local regularity of `Q_s` from an ARBITRARY
distribution (generalisation of `SolvOpsAux.dirac0_localReg` to `s`, the perturbation bound of
`SolvInstBackOpPPert.lean`; same `c` as `exists_c_diracReg`), then the closed-graph argument of
`SolvOpsAux.gmap_garding_main'` with `X = H¹(TM) × H¹`, `Z = H⁰(TM) × H⁰`, `Y = H⁰(Λ¹) × H⁰` and
`Q` = the dual of the test-side Dirac system on functionals of tests (`dirac_dist_eq` for the
identification on `H¹`). -/
theorem exists_c_diracGard : ∃ c > 0, ∀ (D : G2Datum) (O : SolvOps D), SmallT D c →
    ∀ s ∈ Icc (0 : ℝ) 1, DiracGard O s := by
  obtain ⟨c, hc, h⟩ := SolvOpsAux.exists_c_diracGard_main
  exact ⟨c, hc, fun D O hS s hs => h D O hS s hs⟩

/-- **Regularity from `L²` for the formal `L²_φ`-adjoint of `Q_s`** (weak form; `D` only):
if `z, h ∈ L²(Λ¹) × L²` and `⟪z, Q_s(V, u)⟫ = ⟪h, (V♭, u)⟫` for all smooth `(V, u)`, then
`z ∈ H¹`. (`Q_s` on smooth pairs is `(diracS D s V u, d*V♭)`, `SolvOps.dirac_sm`.) -/
def DiracAdjReg (D : G2Datum) (s : ℝ) : Prop :=
  ∀ z h : HF D.toSevenManifold 1 0 × HF D.toSevenManifold 0 0,
    (∀ (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ), SmoothVF D.toSevenManifold V →
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u →
        ⟪toL2 D 1 z.1, smL D 1 (diracS D s V u)⟫ +
          ⟪toL2 D 0 z.2, smL D 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)))⟫ =
        ⟪toL2 D 1 h.1, smL D 1 (flatφ D.φ V)⟫ +
          ⟪toL2 D 0 h.2, smL D 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u)⟫) →
    RegF 1 z.1 ∧ RegF 1 z.2

/-- **Cokernel of `Q_s`, maximality in the ellipticity lemma for `𝔻^(t)`.** Universal `c > 0` (take it equal
to that of `exists_c_diracGard`, by `SmallT.mono` any smaller one also works): under
`|T₁| ≤ c|τ₀|`, `DiracAdjReg D s` for every `s ∈ [0,1]`. Proof plan: `l2_transpose` turns the
hypothesis into `dist(z) ∘ Bₛ = dist(h ∘ ♭-pairing)` on tests, where `Bₛ = J ∘ Qₛ ∘ J_V⁻¹` is the
backward (test-side) operator built from the primal Dirac operators and the pairings `jMap`,
`gjMap`/`pairPullbackJ` (`SolvInstBackOpJ`, `…GJ`, `…PPull`); its principal symbol is
`J σ(Qₛ) J_V⁻¹`, bijective under smallness (square system); `RegAux.regularity_transfer` with
`t = 0`, `r = 1` (from an arbitrary distribution). -/
theorem exists_c_diracAdjReg : ∃ c > 0, ∀ D : G2Datum, SmallT D c →
    ∀ s ∈ Icc (0 : ℝ) 1, DiracAdjReg D s := by
  obtain ⟨c, hc, h⟩ := DiracAdj.exists_c_diracAdjReg_main
  exact ⟨c, hc, fun D hS s hs z h' H => h D hS s hs z h' H⟩

/-- **Gårding inequality for `𝒟 = (P, dP, 𝔤*)` on `H¹(Λ³)`** (same statement as `GardD` of
`SolvInstStepsSplitRC.lean`). -/
def DGard : Prop :=
  ∃ C : ℝ, ∀ η : HF D.toSevenManifold 3 1, ‖η‖ ≤ C * (‖O.P η‖ + ‖O.dP η‖ + ‖O.gauge η‖ +
    ‖(formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num) η‖)

/-- **Copy of `gmap_garding_main'`.** `𝒟` satisfies Gårding (no smallness:
the symbol lemma, (ii), injective symbol, `d_hinj`). Proof plan: `Elliptic.exists_norm_le_of_regularity`
with `X = H¹(Λ³)`, `Z = H⁰(Λ³)`, `Y = H⁰(Λ⁴) × H⁰(Λ⁵) × H⁰(Λ¹)`, `Q` = the three test-side duals
(`explT_P`, `explT_dP`, `explT_gauge`); regularity from `SolvOpsAux.dLocalReg` (which starts from an
arbitrary distribution); identification on `H¹` by `explT_dist_eq`. -/
theorem dGard : DGard O :=
  SolvOpsAux.dgard_main_exists D O

/-- `χ'` is the formal `g_φ`-adjoint of `d` applied to the `(k+1)`-form `χ` (both smooth):
`⟪dw, χ⟫ = ⟪w, χ'⟫` for every smooth `k`-form `w` (`IsCodiff` of `SolvInstStepsSplit3.lean` is
the case `k = 3`). -/
def IsCodiffK (D : G2Datum) (k : ℕ) (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1))
    (χ' : TauCeti.RoughForm 𝓘₇ D.M ℝ k) : Prop :=
  TauCeti.IsSmoothForm 𝓘₇ ∞ χ ∧ TauCeti.IsSmoothForm 𝓘₇ ∞ χ' ∧
    ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      ⟪smL D (k + 1) (TauCeti.mextDeriv w), smL D (k + 1) χ⟫ = ⟪smL D k w, smL D k χ'⟫

/-- **Degree-generic copy of `GrpE.exists_codiff_aux`, `SolvInstStepsSplit3Aux1`.**
Every smooth `(k+1)`-form has a formal codifferential (`χ' = ±⋆_φ d ⋆_φ χ`, Stokes). -/
theorem exists_codiffK (D : G2Datum) (k : ℕ) (hk : k ≤ 6) (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1))
    (hχ : TauCeti.IsSmoothForm 𝓘₇ ∞ χ) : ∃ χ', IsCodiffK D k χ χ' := by
  obtain ⟨χ', h1, h2⟩ := GrpRWK.codiffK_gen D (k := k) (l := 6 - k) (by omega) χ hχ
  exact ⟨χ', hχ, h1, h2⟩

/-- **The weak `d` of `SolvOps` is the weak `d` by codifferentials:** if
`O.d4 f = incl5 g` (`f ∈ L²(Λ⁴)`, `g ∈ L²(Λ⁵)`) then `⟪g, χ⟫ = ⟪f, χ'⟫` for every codifferential
pair `(χ, χ')`. Proof: `l2_transpose` for `χ` writes the left side as `dist₀(g)(ψ) = dist₋₁(O.d4 f)(ψ)`
(`toDistribution_inclusion`), continuous in `f ∈ H⁰`; the right side is continuous in `f`; both
agree on smooth `f` (`d4_sm`, the definition of `IsCodiffK`); `smH_dense`. -/
theorem d4_codiff (f : HF D.toSevenManifold 4 0) (g : HF D.toSevenManifold 5 0)
    (hfg : O.d4 f = incl5 g) (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ (4 + 1))
    (χ' : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (h : IsCodiffK D 4 χ χ') :
    ⟪toL2 D 5 g, smL D 5 χ⟫ = ⟪toL2 D 4 f, smL D 4 χ'⟫ :=
  GrpRWK.d4_codiff_aux O f g hfg χ χ' h.1 h.2.2

/-- **Step 3 regularity. Regularity of `𝒟` from `L²`, weak form.**
Let `T` be the `L²_φ` extension of `Θ'_φ` (any `T` with the stated values on smooth forms; e.g.
`thetaL2F D` of `SolvInstStepsSplitR.lean`). If `ζ ∈ L²(Λ³)` has weak `dζ = g ∈ L²`, weak
`d(g - τ₀ T ζ) = e ∈ L²` (i.e. `Pζ ∈ L²`, `dPζ ∈ L²`) and `𝔤*ζ = 0` weakly (`ζ ⊥ 𝔤Z`), then
`ζ ∈ H¹`. TRUE: `d(dζ) = 0` weakly, so `d(Θ'ζ) = -τ₀⁻¹ e` (`τ₀ ≠ 0`); `(d, dΘ', 𝔤*)` has injective
symbol (`d_hinj`). Proof plan: `exists_codiffK` + `l2_transpose` + the pointwise identity
"test-side transpose of `d` applied to `J₄χ` = `J₃χ'`" turn the three hypotheses into
`dist(ζ) ∘ Eᵢ.P ∈ H⁰`, then `backSq3_abs`/`dLocalReg` from an arbitrary distribution. -/
theorem dRegW (D : G2Datum) (T : L2F D 3 →L[ℝ] L2F D 4)
    (hT : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      T (smL D 3 w) = smL D 4 (fun x => (fderiv ℝ Theta (D.φ x) (w x) : Alt 4)))
    (ζ : L2F D 3) (g : L2F D 4) (e : L2F D 5)
    (hg : ∀ χ χ', IsCodiffK D 3 χ χ' → ⟪g, smL D 4 χ⟫ = ⟪ζ, smL D 3 χ'⟫)
    (he : ∀ χ χ', IsCodiffK D 4 χ χ' → ⟪e, smL D 5 χ⟫ = ⟪g - D.τ₀ • T ζ, smL D 4 χ'⟫)
    (hs : ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      ⟪ζ, smL D 3 (D.gaugeMap Z)⟫ = 0) :
    RegF 1 ((toL2 D 3).symm ζ) :=
  RegWA.dRegW_aux D T hT ζ g e (fun k hk χ hχ => exists_codiffK D k hk χ hχ) hg he hs

end Existence
end EinsteinSmallDiameter
