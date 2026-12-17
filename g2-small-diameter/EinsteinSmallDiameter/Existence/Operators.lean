import EinsteinSmallDiameter.Existence.Data
import EinsteinSmallDiameter.Existence.ThetaSmooth
import EinsteinSmallDiameter.G2.HodgeSetup
import EinsteinSmallDiameter.G2.HodgeIdentities
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Interior
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# The operators on forms over a datum

Gauge-independent operators only (the gauge `𝔤*`, the multiplier operator `𝔻̂` and the type
projections are parametrised abstractly in `AbstractLinear.lean`:

* `starφ w` : the Hodge star of the metric and orientation of a positive 3-form `w` (transport of
  Tau Ceti's `Orientation.formHodgeStar` for `G2.o7` through `frame w`);
* `volφ w` : the volume form of `w`;
* `D.ψ` : `Θ(φ)` as a 4-form on `M`;
* `D.P η = dη - τ₀ DΘ_φ(η)`, `D.Q η = Θ(φ+η) - Θ(φ) - DΘ_φ(η)` (the Θ lemma);
* `D.μ V u = d(ι_V ψ + u φ)`;
* `D.gaugeMap Z = L_Zφ = d(ι_Zφ) + ι_Z dφ`.

Lemmas: `starφ_self_eq_Theta`, `wedge_Theta_eq_volφ`, `T₁_add`, `chartReading_mextDeriv`.
-/

open scoped Manifold ContDiff
open Bundle

namespace EinsteinSmallDiameter
namespace Existence

open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The Hodge star `∗_w : Λᵏ → Λˡ` (`k + l = 7`) of the metric `g_w` and orientation of a positive
3-form `w = A^*φ₀`: `∗_w β = A^*(∗₀ (A⁻¹)^*β)`, where `∗₀` is Tau Ceti's
`Orientation.formHodgeStar` for the orientation `G2.o7` (`vol = -e⁰¹²³⁴⁵⁶`).
Frame-independent because the stabiliser of `φ₀` is in `SO(7)` (see
`G2Frame.lean`; not needed for the definition). -/
noncomputable def starφ (w : Alt 3) {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (β : Alt k) :
    Alt l :=
  pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
    (o7.formHodgeStar hkl (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) β))

/-- The volume form `vol_w = A^* vol₀` of a positive 3-form `w = A^*φ₀` (`vol₀` the volume form
of `G2.o7`). -/
noncomputable def volφ (w : Alt 3) : Alt 7 :=
  pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
    (AlternatingMap.toContinuousAlternatingMap o7.volumeForm)

/-- `3 + 4 = dim ℝ⁷`. -/
theorem three_add_four : 3 + 4 = Module.finrank ℝ E7 := by
  rw [G2.finrank_E7.out]

/-- **Lemma.** `∗_w w = Θ(w)` for positive `w` (the definition `Θ(φ) = ∗_φ φ`).
Proof: by frame transport (`frame_spec`, `Theta_eq_pullAlt`) this is `∗₀ φ₀ = ψ₀` for the
orientation `o7`, which is the G₂ files' Hodge-star bridge (`G2/Hodge*.lean`;
`psiC_hodge` in the docstring of `G2.psi0`). -/
theorem starφ_self_eq_Theta {w : Alt 3} (hw : IsPositive w) :
    starφ w three_add_four w = Theta w := by
  have h := frame_spec hw
  rw [stdPhi_eq_phi0] at h
  unfold starφ Theta
  rw [stdPsi_eq_psi0]
  generalize frame w = A at *
  subst h
  have h2 : pullAlt (((A).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (pullAlt (A : E7 →L[ℝ] E7) phi0) = phi0 := by
    rw [← pullAlt_comp]
    convert pullAlt_id phi0 using 2
    ext v; simp
  rw [h2]
  convert congrArg (pullAlt (A : E7 →L[ℝ] E7)) hodgeStar_phi0 using 3

/-- Naturality of the wedge product under `pullAlt`, in the form used for `α ∧ β = c V`. -/
theorem wedge_pullAlt_of_eq (A : E7 →L[ℝ] E7) (α : Alt 3) (β : Alt 4) (c : ℝ) (V : Alt 7)
    (h : ContinuousAlternatingMap.wedge α β = c • V) :
    ContinuousAlternatingMap.wedge (pullAlt A α) (pullAlt A β) = c • pullAlt A V := by
  have h1 := ContinuousAlternatingMap.wedge_compContinuousLinearMap A α β
  unfold pullAlt
  refine h1.trans ?_
  rw [h]
  ext v
  rfl

/-- `φ₀ ∧ ψ₀ = 7 vol₀` as an identity of alternating forms (from `G2.phi0_wedge_psi0`). -/
theorem phi0_wedge_psi0_eq : ContinuousAlternatingMap.wedge phi0 psi0 =
    (7:ℝ) • (AlternatingMap.toContinuousAlternatingMap o7.volumeForm : Alt 7) := by
  ext v
  have := phi0_wedge_psi0 v
  rw [this]
  simp

/-- **Lemma.** `w ∧ Θ(w) = 7 vol_w` for positive `w` (`|φ₀|² = 7`, `α ∧ ∗α = |α|² vol`).
Proof: transport to `φ₀` (`ContinuousAlternatingMap.wedge` is natural under `pullAlt`:
`TauCeti` naturality of `pairedWedge` under `compContinuousLinearMap`), then
`Orientation.wedge_formHodgeStar_apply` with `⟨φ₀, φ₀⟩ = 7` (seven monomials of norm one,
`G2.inner_expand`). -/
theorem wedge_Theta_eq_volφ {w : Alt 3} (hw : IsPositive w) :
    ContinuousAlternatingMap.wedge w (Theta w) = (7 : ℝ) • volφ w := by
  have h := frame_spec hw
  rw [stdPhi_eq_phi0] at h
  unfold Theta volφ
  rw [stdPsi_eq_psi0]
  generalize frame w = A at *
  subst h
  exact wedge_pullAlt_of_eq _ _ _ _ _ phi0_wedge_psi0_eq

namespace G2Datum

variable (D : G2Datum)

/-- `ψ = Θ(φ)` as a 4-form on `M`. -/
noncomputable def ψ : TauCeti.RoughForm 𝓘₇ D.M ℝ 4 := fun x => Theta (D.φ x)

/-- The linearised torsion operator `P_φ η = dη - τ₀ Θ'_φ η`, with
`Θ'_φ = DΘ_φ` the Fréchet derivative of `Θ` at `φ(x)`. -/
noncomputable def P (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) : TauCeti.RoughForm 𝓘₇ D.M ℝ 4 :=
  fun x => atPoint (k := 4) (TauCeti.mextDeriv η) x - D.τ₀ • fderiv ℝ Theta (D.φ x) (η x)

/-- The quadratic remainder `Q_φ(η) = Θ(φ+η) - Θ(φ) - Θ'_φ η` (the Θ lemma). -/
noncomputable def Q (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) : TauCeti.RoughForm 𝓘₇ D.M ℝ 4 :=
  fun x => thetaRem (D.φ x) (η x)

/-- The multiplier `μ_φ(V, u) = d(ι_V ψ + u φ)`. -/
noncomputable def μ (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ) :
    TauCeti.RoughForm 𝓘₇ D.M ℝ 4 :=
  TauCeti.mextDeriv (fun x => atPoint (k := 3) (TauCeti.RoughForm.interior V D.ψ) x + u x • atPoint D.φ x)

/-- The infinitesimal diffeomorphism action `𝔤_φ Z = L_Zφ = d(ι_Zφ) + ι_Z dφ`. -/
noncomputable def gaugeMap (Z : (x : D.M) → TangentSpace 𝓘₇ x) : TauCeti.RoughForm 𝓘₇ D.M ℝ 3 :=
  fun x => atPoint (k := 3) (TauCeti.mextDeriv (TauCeti.RoughForm.interior Z D.φ)) x +
    atPoint (k := 3) (TauCeti.RoughForm.interior Z (TauCeti.mextDeriv D.φ)) x

/-- **Lemma (expansion of the torsion).** For a `C¹` 3-form `η`,
`T₁(φ+η) = T₁(φ) + P_φη - τ₀ Q_φ(η)` pointwise.
Proof: `TauCeti.mextDeriv_add` (both `φ` and `η` are differentiable in charts: `D.smooth`,
`hη`; extract `DifferentiableWithinAt` of `inChartAt` from `IsSmoothForm` via
`TauCeti.isSmoothForm_def` and the chart description of `ContMDiff` sections), then unfold
`G2Datum.T₁`, `P`, `Q`, `thetaRem` and `abel`/`module`. -/
theorem T₁_add (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (x : D.M) :
    atPoint (k := 4) (TauCeti.mextDeriv (fun y => D.φ y + η y)) x -
        D.τ₀ • Theta (D.φ x + η x) =
      D.T₁ x + D.P η x - D.τ₀ • D.Q η x := by
  have hφ1 : TauCeti.IsSmoothForm 𝓘₇ 1 D.φ := D.smooth.of_le (by simp)
  have hd1 := (hφ1.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
  have hd2 := (hη.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
  have h := TauCeti.mextDeriv_add (φ := D.φ) (η := η) (x := x) hd1 hd2
  have h' : atPoint (k := 4) (TauCeti.mextDeriv (fun y => D.φ y + η y)) x =
      atPoint (k := 4) (TauCeti.mextDeriv D.φ) x + atPoint (k := 4) (TauCeti.mextDeriv η) x := h
  rw [h']
  have key : ∀ (a b c d e : Alt 4) (t : ℝ),
      a + b - t • c = a - t • d + (b - t • e) - t • (c - d - e) := by
    intros; module
  simp only [G2Datum.T₁, G2Datum.P, G2Datum.Q, thetaRem]
  exact key (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x) (atPoint (k := 4) (TauCeti.mextDeriv η) x)
    (Theta (D.φ x + η x)) (Theta (D.φ x)) ((fderiv ℝ Theta (D.φ x)) (η x)) D.τ₀

end G2Datum

/-- **Lemma (chart-reading formula for `d`).** For a `C²` map `Φ : ℝ⁷ → M` and a `C¹` form `u`,
the reading of `du` in `Φ` is the flat exterior derivative of the reading of `u`:
`(Φ^*du)_p = d(Φ^*u)_p` (Mathlib's `extDeriv` on `E7`). This is how every estimate
is moved into Euclidean balls.
Proof: `chartReading Φ u = TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u` (unfold `mpullback_apply`), naturality
`TauCeti.mpullback_mextDeriv_at` (needs `ContMDiffAt 𝓘₇ 𝓘₇ 2 Φ p` and the `C¹` section hypothesis
at `Φ p`, from `TauCeti.isSmoothForm_def`), and on the model space `E7` itself `mextDeriv`
agrees with `extDeriv` (the chart is the identity: unfold `TauCeti.mextDeriv`,
`mextDerivWithin` with `extChartAt 𝓘₇ p = id`, `extDerivWithin_univ`). -/
theorem chartReading_mextDeriv {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] {k : ℕ} (Φ : E7 → M) (hΦ : ContMDiff 𝓘₇ 𝓘₇ 2 Φ)
    (u : TauCeti.RoughForm 𝓘₇ M ℝ k) (hu : TauCeti.IsSmoothForm 𝓘₇ 1 u) (p : E7) :
    chartReading Φ (TauCeti.mextDeriv u) p = extDeriv (chartReading Φ u) p := by
  have h1 := TauCeti.mpullback_mextDeriv_at (I := 𝓘₇) (I' := 𝓘₇) (hΦ.contMDiffAt (x := p))
    ((TauCeti.isSmoothForm_def 1 u).mp hu (Φ p))
  have h2 : chartReading Φ u = TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u := by
    funext q; ext v; exact (TauCeti.mpullback_apply Φ u q v).symm
  have h3 : chartReading Φ (TauCeti.mextDeriv u) p =
      TauCeti.mpullback 𝓘₇ 𝓘₇ Φ (TauCeti.mextDeriv u) p := by
    ext v; exact (TauCeti.mpullback_apply Φ _ p v).symm
  rw [h3, h1, h2, TauCeti.mextDeriv_eq_extDeriv]

end Existence
end EinsteinSmallDiameter
