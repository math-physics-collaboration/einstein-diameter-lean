import EinsteinSmallDiameter.Existence.Operators
import EinsteinSmallDiameter.Existence.G2Projections
import EinsteinSmallDiameter.Existence.GaugeOperatorsAux3

/-!
# The gauge-fixed operator `𝒟_𝖳` on forms over a manifold modelled on `ℝ⁷` (Route A)

The operator `𝒟_φη = (P_φη, d(Θ'_φη), 𝔤*_φη)`, with the gauge of Route A:
`𝔤*_φ(𝖳_φη) = 0`, `𝖳 = 1 - (7/9)π₁`.

Pointwise operators at a positive 3-form `w` are transported from `φ₀` through the chosen frame
(`frame w`): `𝖳_w η = A^*(𝖳 (A⁻¹)^*η)` for `w = A^*φ₀` (frame independence follows from
`pi1_pullAlt` and `G2Frame.lean`). The adjoint of `𝔤Z = L_Zφ = d(ι_Zφ) + ι_Z dφ` is the
tensorial 1-form `(𝔤*ζ)(Z) = ⟨ι_Zφ, d*ζ⟩_φ + ⟨ι_Z dφ, ζ⟩_φ`, with `d* = -∗d∗` on 3-forms in
dimension 7.

Lemma: `fderiv_Theta_eq_star_opS` (the Θ lemma: `Θ'_w = ∗_w 𝖲_w`).
-/

open scoped Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Transport of a pointwise operator `L` on `Λ³` from `φ₀` to the positive form `w`. -/
noncomputable def transport3 (w : Alt 3) (L : Alt 3 → Alt 3) (η : Alt 3) : Alt 3 :=
  pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
    (L (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η))

/-- `𝖳_w = 1 - (7/9)π₁` at `w`. -/
noncomputable def opTφ (w : Alt 3) : Alt 3 → Alt 3 := transport3 w opT

/-- `𝖲_w = -1 + (7/3)π₁ + 2π₇` at `w`. -/
noncomputable def opSφ (w : Alt 3) : Alt 3 → Alt 3 := transport3 w opS

/-- The standard inner product of 2-forms, `(1/2)∑ᵢⱼ αᵢⱼβᵢⱼ`. -/
noncomputable def altInner2 (α β : Alt 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, α ![E7.e i, E7.e j] * β ![E7.e i, E7.e j]

/-- Inner product of 2-forms in the metric of `w`. -/
noncomputable def inner2φ (w : Alt 3) (α β : Alt 2) : ℝ :=
  altInner2 (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) α)
    (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) β)

/-- Inner product of 3-forms in the metric of `w`. -/
noncomputable def inner3φ (w : Alt 3) (η ζ : Alt 3) : ℝ :=
  altInner3 (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)
    (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ)

/-- `5 + 2 = dim ℝ⁷`. -/
theorem five_add_two : 5 + 2 = Module.finrank ℝ E7 := by
  rw [G2.finrank_E7.out]

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]

/-- The codifferential `d*ζ = -∗d∗ζ` of a 3-form for the metric of `φ` (dimension 7). -/
noncomputable def codiff3 (φ ζ : TauCeti.RoughForm 𝓘₇ M ℝ 3) : TauCeti.RoughForm 𝓘₇ M ℝ 2 :=
  fun x => -(starφ (φ x) five_add_two
    (atPoint (k := 5) (TauCeti.mextDeriv (fun y => starφ (φ y) three_add_four (ζ y))) x))

/-- The gauge functional `(𝔤*_φζ)_x(Z) = ⟨ι_Zφ, d*ζ⟩_φ + ⟨ι_Z dφ, ζ⟩_φ` (the formal adjoint of
`Z ↦ L_Zφ`, as a 1-form evaluated on `Z`). -/
noncomputable def gaugeFun (φ ζ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (x : M) (Z : E7) : ℝ :=
  inner2φ (φ x) ((φ x).curryLeft Z) (codiff3 φ ζ x) +
    inner3φ (φ x) ((atPoint (k := 4) (TauCeti.mextDeriv φ) x).curryLeft Z) (ζ x)

/-- The gauge condition of Route A: `𝔤*_φ(𝖳_φη) = 0`. -/
def GaugeCondT (φ η : TauCeti.RoughForm 𝓘₇ M ℝ 3) : Prop :=
  ∀ x Z, gaugeFun φ (fun y => opTφ (φ y) (η y)) x Z = 0

/-- `η` lies in the kernel of the torsion-free limit operator `𝒟_{𝖳,0}` (`τ₀ = 0`):
`dη = 0`, `d(∗_φ𝖲_φη) = 0`, `𝔤*_φ(𝖳_φη) = 0` (Route A gauge). -/
def IsKernelDT0 (φ η : TauCeti.RoughForm 𝓘₇ M ℝ 3) : Prop :=
  (∀ x, atPoint (k := 4) (TauCeti.mextDeriv η) x = 0) ∧
    (∀ x, atPoint (k := 5) (TauCeti.mextDeriv
      (fun y => starφ (φ y) three_add_four (opSφ (φ y) (η y)))) x = 0) ∧
    GaugeCondT φ η

/-- **Lemma (Θ lemma, derivative formula; Joyce Prop. 10.3.5).** For positive `w`,
`DΘ_w(η) = ∗_w 𝖲_w η`. Proof: by `fderiv_Theta_derivAct` and `surjective_derivAct_phi0`
(transported to `w` by `Theta_pullAlt`) it suffices to check `∗₀𝖲(D_aφ₀) = D_aψ₀` for the 49
elementary `a = E_{pq}`: a finite computation with `G2.phiC`, `G2.psiC` and the Hodge-star
bridge `G2/HodgeStar.lean` (or: `𝖲` is `G₂`-equivariant and both sides are equivariant in `a`, so by
Schur it suffices to check one `a` in each of the components `𝔤𝔩(7) = ℝ ⊕ Λ²₇ ⊕ 𝔤₂ ⊕ S²₀`:
`a = 1` gives `𝖲φ₀ = (4/3)φ₀ ↔ Θ` homogeneous of degree `4/3`). -/
theorem fderiv_Theta_eq_star_opS {w : Alt 3} (hw : IsPositive w) (η : Alt 3) :
    fderiv ℝ Theta w η = starφ w three_add_four (opSφ w η) := by
  have hwA : w = pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) phi0 := by
    rw [← stdPhi_eq_phi0]; exact frame_spec hw
  have hTh : Theta w = pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) psi0 := by
    unfold Theta; rw [stdPsi_eq_psi0]
  unfold starφ opSφ transport3
  generalize hA : frame w = A at hwA hTh ⊢
  obtain ⟨b, hb⟩ := surjective_derivAct_phi0
    (pullAlt (((A.symm : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7) η)
  simp only at hb
  let a : E7 →L[ℝ] E7 := ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp
    (b.comp ((A : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7))
  have hab : ∀ v, b (A v) = A (a v) := by intro v; simp [a]
  have hη : η = derivAct a w := by
    rw [hwA, derivAct_pullAlt A a b hab, hb, pullAlt_pullAlt_symm]
  calc fderiv ℝ Theta w η = fderiv ℝ Theta w (derivAct a w) := by rw [← hη]
    _ = derivAct a (Theta w) := fderiv_Theta_derivAct hw a
    _ = derivAct a (pullAlt (A : E7 →L[ℝ] E7) psi0) := by rw [hTh]
    _ = pullAlt (A : E7 →L[ℝ] E7) (derivAct b psi0) := derivAct_pullAlt A a b hab _
    _ = pullAlt (A : E7 →L[ℝ] E7)
          (o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (opS (derivAct b phi0))) := by
        rw [star_opS_derivAct]
    _ = _ := by
        rw [hb, pullAlt_symm_pullAlt]

end Existence
end EinsteinSmallDiameter
