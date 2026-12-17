import EinsteinSmallDiameter.Existence.SolvInstL2Forms
import EinsteinSmallDiameter.Existence.SolvInstBackOpFin
import EinsteinSmallDiameter.Existence.SolvInstBackOpDFin
import EinsteinSmallDiameter.Existence.SolvInstBackOpGFin
import EinsteinSmallDiameter.Existence.SolvInstBackOpPFin
import EinsteinSmallDiameter.Existence.SolvInstBackOpPFinS

/-!
# Linear split, part R: elliptic regularity of the concrete operators

Regularity is stated as a *predicate on Sobolev classes* (`RegF s u`: the class `u ∈ Hʳ` comes from
`Hˢ`), so that no operator has to be extended to every Sobolev order: `SolvOps` (unchanged) gives
each operator on one order, and a proof of a statement below re-derives the distributional
operator (its transpose `L`) with the `IsWeakOp` toolkit (`SolvInstOpsAux*.lean`); the identity
`toDistribution (O.op u) = L (toDistribution u)` holds on smooth `u` (the `_sm` field) and hence
everywhere by density (`smH_dense`, `smV_dense`) and continuity. Then
`Elliptic.memSobolev_of_memSobolev_localOperatorDualCLM` applies once the principal symbol
of the (squared) operator is identified.

**Shared sub-step (factored out into `SolvInstStepsSplitRegAux.lean`):**
the principal symbol of a transpose of a composite of pointwise smooth bundle maps and `d` is the
composite with `d` replaced by `ξ ∧ ·` (`TauCeti.mextDerivSection` has symbol `ξ ∧`, order-0 maps are
their own symbol, symbols multiply); the bijectivity then reduces to the pointwise algebra already
proved in `DiracFactor.lean` / `DTFactor.lean` / `ChartSystemSymbol*.lean`, transported by `frame`.

Statements: `exists_c_diracReg`, `diracReg_zero`, `dReg`, `dtReg`, `gmap_garding` (symbol);
`smoothV_of_forall_memSobolev` (copy of the form case); `smooth_of_regF`,
`smoothV_of_regV`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

/-- `u ∈ Hʳ(Λᵏ)` has regularity `s ≥ r`: it is the image of an element of `Hˢ`. -/
def RegF {D : SevenManifold} {k : ℕ} {r : ℝ} (s : ℝ) (u : HF D k r) : Prop :=
  ∃ (h : r ≤ s) (u' : HF D k s), (formSCP D k).inclusion h u' = u

/-- `V ∈ Hʳ(TM)` has regularity `s ≥ r`. -/
def RegV {D : SevenManifold} {r : ℝ} (s : ℝ) (V : HVF D r) : Prop :=
  ∃ (h : r ≤ s) (V' : HVF D s), (vecSCP D).inclusion h V' = V

/-- The pointwise torsion smallness `|T₁|_{g_φ} ≤ c|τ₀|` (the smallness behind (I3)). -/
def SmallT (D : G2Datum) (c : ℝ) : Prop := ∀ x, formNorm (D.φ x) (D.T₁ x) ≤ c * |D.τ₀|

/-- Smallness is monotone in the constant. -/
theorem SmallT.mono {D : G2Datum} {c c' : ℝ} (h : SmallT D c) (hc : c ≤ c') : SmallT D c' :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))

variable {D : G2Datum} (O : SolvOps D)

/-- Regularity of `Q_s = (𝔻⁽ˢ⁾, d*)` (gain of one derivative, every order `k ≥ 0`). -/
def DiracReg (s : ℝ) : Prop :=
  ∀ (k : ℕ) (v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1),
    RegF (k : ℝ) (O.dirac s v).1 → RegF (k : ℝ) (O.dirac s v).2 →
      RegV ((k : ℝ) + 1) v.1 ∧ RegF ((k : ℝ) + 1) v.2

/-- Regularity of `𝒟 = (P, dP, 𝔤*)` on `H¹(Λ³)` (slice `𝔤*η = 0`; `d(Θ'η) = -τ₀⁻¹dPη`). -/
def DReg : Prop :=
  ∀ (k : ℕ) (η : HF D.toSevenManifold 3 1), RegF (k : ℝ) (O.P η) → RegF (k : ℝ) (O.dP η) →
    RegF (k : ℝ) (O.gauge η) → RegF ((k : ℝ) + 1) η

/-- Regularity of `𝒟_𝖳 = (P, dP, 𝔤*𝖳)` on `H¹(Λ³)` (Route A slice). -/
def DTReg : Prop :=
  ∀ (k : ℕ) (η : HF D.toSevenManifold 3 1), RegF (k : ℝ) (O.P η) → RegF (k : ℝ) (O.dP η) →
    RegF (k : ℝ) (O.gaugeT η) → RegF ((k : ℝ) + 1) η

/-- **Ellipticity lemma for `𝔻^(t)`, (I3).** There is a universal `c > 0` such that for
`|T₁| ≤ c|τ₀|` every `Q_s`, `s ∈ [0,1]`, is regular. Proof plan: the symbol of
`𝔻⁽ˢ⁾ - 𝔻` is `s τ₀⁻¹ (ι T₁)∧σ(μ)`, bounded by `C c |ξ|` (`|φ|, |ψ|` are universal in `g_φ`), the symbol of
`(𝔻, d*)` has singular values `≥ |ξ|` (the Dirac lemma, (i), `DiracFactor.lean`), so for `C c < 1` it is
bijective; regularity from `Elliptic.memSobolev_of_memSobolev_localOperatorDualCLM` (square system,
order 1, any starting order) applied to the transpose, see the module docstring. -/
theorem exists_c_diracReg : ∃ c > 0, ∀ (D : G2Datum) (O : SolvOps D), SmallT D c →
    ∀ s ∈ Icc (0 : ℝ) 1, DiracReg O s := by
  obtain ⟨c, hc, h⟩ := SolvOpsAux.diracReg_small_main
  exact ⟨c, hc, fun D O hS s hs k v h₁ h₂ => h D O hS s hs k v h₁ h₂⟩

/-- **`(𝔻, d*)` is regular with no smallness** (its symbol is that of `𝔻̂`,
the Dirac lemma, (i)). Same proof as `exists_c_diracReg` at `s = 0`. -/
theorem diracReg_zero : DiracReg O 0 := fun k v h₁ h₂ =>
  SolvOpsAux.diracReg_zero_main D O k v h₁ h₂

/-- **`𝒟` is regular** (the symbol lemma, (ii): injective symbol; square system
`𝒟^t𝒟` of order 2, `Elliptic.memSobolev_of_memSobolev_localOperatorDualCLM` with `r = 2` applied to
`(𝒟^t𝒟)ᵗ`, then one order is lost by `𝒟^t`, so `k ↦ k + 1`). -/
theorem dReg : DReg O := fun k η h₁ h₂ h₃ =>
  SolvOpsAux.dReg_main D O k η h₁ h₂ h₃

/-- **`𝒟_𝖳` is regular** (injective symbol of `𝒟_𝖳`; `DTFactor.dT_dirac_factor`
gives `𝒦_𝖳𝒟_𝖳 = Δ`, so `𝒟_𝖳^t𝒟_𝖳` has bijective symbol). As `dReg`. -/
theorem dtReg : DTReg O := fun k η h₁ h₂ h₃ =>
  SolvOpsAux.dtReg_main D O k η h₁ h₂ h₃

/-- **Gårding inequality for `𝔤 : Z ↦ L_Zφ`** (injective symbol,
the symbol lemma, (iii)): `‖W‖_{H¹} ≤ C(‖𝔤W‖_{L²} + ‖W‖_{H⁰})`. Proof plan:
`Elliptic.exists_norm_le_of_regularity` with `X = H¹(TM)`, `Z = H⁰(TM)`, `Y = H⁰(Λ³)`, the
distributional `𝔤` (transpose, `IsWeakOp` toolkit) and regularity of `𝔤` from `H⁰`
(square system `𝔤^t𝔤`, order 2, symbol positive). -/
theorem gmap_garding : ∃ C : ℝ, ∀ W : HVF D.toSevenManifold 1,
    ‖W‖ ≤ C * (‖O.gmap W‖ + ‖(vecSCP D.toSevenManifold).inclusion (by norm_num : (0 : ℝ) ≤ 1) W‖) :=
  SolvOpsAux.gmap_garding_main D O

/-- **Smooth = `H^∞` for vector fields** (copy of the proof of
`smooth_of_forall_memSobolev` for forms, with `vecSCP` and `distOfV`). -/
theorem smoothV_of_forall_memSobolev (D : SevenManifold)
    (T : BundleDistribution 𝓘(ℝ, CoordinateSpace 7) D.M (CoordinateSpace 7)
      (fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x))
    (hT : ∀ s, (vecSCP D).MemSobolev s T) :
    ∃ V : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D V ∧ distOfV D V = T := by
  obtain ⟨w', hw', he⟩ := SolvOpsAux.smooth_of_forall_generic (vecSCP D) T hT
  exact ⟨fun x => w' x, hw', he⟩

/-- A class with regularity of every order is the class of a smooth form.
Proof: `smooth_of_forall_memSobolev` applied to `toDistribution u` (`memSobolev_toDistribution`,
`toDistribution_inclusion`), then `smH` of the smooth form is `u` (`toDistribution_injective`,
`toDistribution_ofMemSobolev`). -/
theorem smooth_of_regF {D : SevenManifold} {k : ℕ} {r : ℝ} (u : HF D k r)
    (h : ∀ s : ℝ, r ≤ s → RegF s u) :
    ∃ w : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ w ∧ smH D k r w = u := by
  have hT : ∀ s, (formSCP D k).MemSobolev s ((formSCP D k).toDistribution r u) := by
    intro s
    rcases le_total r s with hs | hs
    · obtain ⟨_, u', hu'⟩ := h s hs
      rw [← hu', (formSCP D k).toDistribution_inclusion]
      exact (formSCP D k).memSobolev_toDistribution s u'
    · exact ((formSCP D k).memSobolev_toDistribution r u).mono hs
  obtain ⟨w, hw, he⟩ := smooth_of_forall_memSobolev D _ hT
  refine ⟨w, hw, ?_⟩
  have hm := memSobolev_ofSection D w hw r
  unfold smH
  rw [dif_pos hm]
  apply (formSCP D k).toDistribution_injective r
  rw [(formSCP D k).toDistribution_ofMemSobolev r hm, he]

/-- The same for vector fields (`smoothV_of_forall_memSobolev`). -/
theorem smoothV_of_regV {D : SevenManifold} {r : ℝ} (V : HVF D r)
    (h : ∀ s : ℝ, r ≤ s → RegV s V) :
    ∃ V' : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D V' ∧ smV D r V' = V := by
  have hT : ∀ s, (vecSCP D).MemSobolev s ((vecSCP D).toDistribution r V) := by
    intro s
    rcases le_total r s with hs | hs
    · obtain ⟨_, u', hu'⟩ := h s hs
      rw [← hu', (vecSCP D).toDistribution_inclusion]
      exact (vecSCP D).memSobolev_toDistribution s u'
    · exact ((vecSCP D).memSobolev_toDistribution r V).mono hs
  obtain ⟨W, hW, he⟩ := smoothV_of_forall_memSobolev D _ hT
  refine ⟨W, hW, ?_⟩
  have hm := memSobolev_ofVF' W hW r
  unfold smV
  rw [dif_pos hm]
  apply (vecSCP D).toDistribution_injective r
  rw [(vecSCP D).toDistribution_ofMemSobolev r hm, he]

end Existence
end EinsteinSmallDiameter
