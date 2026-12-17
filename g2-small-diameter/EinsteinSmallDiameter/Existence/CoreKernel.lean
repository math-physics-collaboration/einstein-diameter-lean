import EinsteinSmallDiameter.Existence.CoreProduct
import EinsteinSmallDiameter.Existence.CoreSteps
import EinsteinSmallDiameter.Existence.CoreKernelAux

/-!
# The core Liouville proposition in components (Steps 1-3)

Standing hypotheses (those of `prop_core`):
`η` a smooth 3-form on `ℝ³ × Y` with `IsKernelDT0 (phiN Y) η` and
`formNorm (phiN Y p) (η p) ≤ C (1 + r(p.2))^δ`, `δ < 0`.

Components (B1): `a = η(X₀,X₁,X₂)`; `b_{ij} = ι_{Xⱼ}ι_{Xᵢ}η` restricted to slices (1-forms on `Y`);
`νᵢ = ι_{Xᵢ}η` restricted to slices (2-forms on `Y`); `c = η` restricted to slices (3-form on `Y`).
`fN` is the `Λ³₁` coefficient (`η = fφ + ∗(α∧φ) + γ`, `f = ⟨η, φ⟩/7`).

Contents: `fN`, `fN_le_formNorm`, `pi1_eq_zero_of_fN`, `eq_zero_of_components`.
`CoreLiouville.prop_core` uses the proofs
`CoreStep1.fN_regular_prodHarmonic'`, `CorePi7.core_pi7_zero'`, `CoreStep2.core_step2'`,
`CoreStep3.core_step3'`.
-/

open scoped ContDiff Manifold Topology
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreKernel

open Construction CoreProduct

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

/-- The `Λ³₁` coefficient `f = ⟨η, φ_N⟩_{g}/7` of a 3-form at `p` (`η = fφ_N + …`). -/
noncomputable def fN (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (p : E3 × Y.ah.Y) : ℝ :=
  inner3φ (phiN Y p) (η p) (phiN Y p) / 7

/-- **Lemma (pointwise).** `|f| ≤ K · |η|_{φ_N}`.
Proof: `inner3φ w η w = altInner3 (A⁻¹^*η) φ₀` (`frame_spec`, `stdPhi_eq_phi0`), Cauchy–Schwarz for
`altInner3` (it is a positive multiple of `formInner`, `altInner3_eq_formInner`) and equivalence of
the Euclidean and operator norms on `Alt 3` (finite dimension); `K = √7 · const`. -/
theorem fN_le_formNorm : ∃ K : ℝ, ∀ (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) p,
    |fN Y η p| ≤ K * formNorm (phiN Y p) (η p) := by
  let L : Alt 3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => altInner3 x G2.phi0
      map_add' := fun x y => altInner3_add_left x y _
      map_smul' := fun c x => altInner3_smul_left c x _ }
  have hc : Continuous L := LinearMap.continuous_of_finiteDimensional L
  let Lc : Alt 3 →L[ℝ] ℝ := ⟨L, hc⟩
  refine ⟨‖Lc‖ / 7, fun η p => ?_⟩
  have hfN : fN Y η p = altInner3 (pullAlt (((frame (phiN Y p)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (η p)) G2.phi0 / 7 := by
    unfold fN inner3φ
    rw [CoreKernelAux.frame_phiN]
  rw [hfN]
  have := Lc.le_opNorm (pullAlt (((frame (phiN Y p)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (η p))
  have h2 : formNorm (phiN Y p) (η p) =
      ‖pullAlt (((frame (phiN Y p)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (η p)‖ := rfl
  rw [h2, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 7), div_le_iff₀ (by norm_num)]
  have e : Lc (pullAlt (((frame (phiN Y p)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (η p)) =
      altInner3 (pullAlt (((frame (phiN Y p)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (η p))
        G2.phi0 := rfl
  rw [e, Real.norm_eq_abs] at this
  nlinarith

/-- **Lemma (pointwise).** If `f = 0` at `p`, the `Λ³₁` part of `η p` vanishes.
Proof: unfold `transport3`, `pi1`; by `frame_spec` the transported `φ_N` is `φ₀`, so the coefficient
`altInner3 (A⁻¹^*η) φ₀ / 7` is `fN` (`inner3φ` unfolds to it); `0 • φ₀ = 0`, `pullAlt` of `0`. -/
theorem pi1_eq_zero_of_fN (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (p : E3 × Y.ah.Y)
    (h : fN Y η p = 0) : transport3 (phiN Y p) pi1 (η p) = 0 := by
  have hfN : fN Y η p = altInner3 (pullAlt (((frame (phiN Y p)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (η p)) G2.phi0 / 7 := by
    unfold fN inner3φ
    rw [CoreKernelAux.frame_phiN]
  rw [hfN] at h
  unfold transport3 pi1
  have h0 : altInner3 (pullAlt (((frame (phiN Y p)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (η p))
      G2.phi0 = 0 := by linarith
  rw [h0]; simp
  ext v; simp [pullAlt]

/-- **Lemma (pointwise).** A 3-form on `ℝ³ × Y` whose components all vanish at `p`
vanishes at `p`. Proof: `X₀, X₁, X₂, ι(e₀), …, ι(e₃)` is a basis of `E7` (`e37` is an
isomorphism); a 3-form vanishing on all triples of basis vectors is `0` (multilinear expansion, e.g.
`ContinuousAlternatingMap.ext` + `Basis.ext_alternating`); every basis triple is, up to order and
sign, of one of the four types `(X,X,X)`, `(X,X,ιv)`, `(X,ιv,ιw)`, `(ιu,ιv,ιw)`. -/
theorem eq_zero_of_components (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (p : E3 × Y.ah.Y)
    (hA : atPoint η p ![Xv 0, Xv 1, Xv 2] = 0)
    (hB : ∀ i j, sliceY Y (contractX Y j (contractX Y i η)) p.1 p.2 = 0)
    (hN : ∀ i, sliceY Y (contractX Y i η) p.1 p.2 = 0)
    (hC : sliceY Y η p.1 p.2 = 0) : η p = 0 := by
  have hB' : ∀ i j (v : E4), η p ![Xv i, Xv j, incYL v] = 0 := by
    intro i j v
    have h := congrArg (fun a : E4 [⋀^Fin 1]→L[ℝ] ℝ => a ![v]) (hB i j)
    exact (CoreKernelAux.cur1_apply (η p) (Xv i) (Xv j) v).symm.trans h
  have hN' : ∀ i (v w : E4), η p ![Xv i, incYL v, incYL w] = 0 := by
    intro i v w
    have h := congrArg (fun a : E4 [⋀^Fin 2]→L[ℝ] ℝ => a ![v, w]) (hN i)
    exact (CoreKernelAux.cur2_apply (η p) (Xv i) v w).symm.trans h
  have hC' : ∀ (u v w : E4), η p ![incYL u, incYL v, incYL w] = 0 := by
    intro u v w
    have h := congrArg (fun a : E4 [⋀^Fin 3]→L[ℝ] ℝ => a ![u, v, w]) hC
    exact (CoreKernelAux.comp3_apply (η p) u v w).symm.trans h
  exact CoreKernelAux.eq_zero_of_basis_components (η p) hA hB' hN' hC'

end CoreKernel
end Existence
end EinsteinSmallDiameter
