import EinsteinSmallDiameter.Existence.CoreY
import EinsteinSmallDiameter.Existence.GaugeOperators
import EinsteinSmallDiameter.Construction.CoreModel
import EinsteinSmallDiameter.Existence.CoreModelForm
import EinsteinSmallDiameter.Existence.CoreMultiplierDefs
import EinsteinSmallDiameter.Existence.CoreVector
import EinsteinSmallDiameter.Existence.CoreKernel
import EinsteinSmallDiameter.Existence.CoreProduct
import EinsteinSmallDiameter.Existence.CoreStep1Top
import EinsteinSmallDiameter.Existence.CorePi7
import EinsteinSmallDiameter.Existence.CoreStep2
import EinsteinSmallDiameter.Existence.CoreStep3
import EinsteinSmallDiameter.Existence.CoreVectorV
import EinsteinSmallDiameter.Existence.CoreAsd

/-!
# The core Liouville theorems on `ℝ³ × Y`

`N = ℝ³ × Y` is L3's manifold `E3 × AH.Y`, charted over `ℝ⁷` (`Construction/CoreModel.lean`).
Its `G₂`-structure is `φ_N = dx¹²³ + ∑ᵢ dxⁱ ∧ Wᵢ` (up to the signs fixed by the
conventions). The limit operators are those of `GaugeOperators.lean` (Route A gauge)
and the multiplier operator `𝔻̂₀` defined here.

Proof plans: the core Liouville proposition = Step 1 (a modified harmonicity lemma,
`λ = 7/18`: `f`, `α` harmonic, then `cylinder` with `u = f²`, `|α|²` and `ricciFlat`), Step 2
(remaining `η` closed and co-closed, Hodge Laplacian componentwise on `ℝ³ × Y`, `Λ⁺` parallel,
`cylinder`), Step 3 (Liouville on `ℝ³` in `x`), Step 4 (`kato_asd`, regularisation,
`barrier_comparison`), Step 5 (`integrable_sq_of_decay`, AH5). The core Liouville proposition for gauge pairs: `Δu = 0`,
`cylinder`; then `V♭` harmonic, Bochner with `ricciFlat`, `cylinder`.

`prop_core`, `prop_corevector` are proved from the primed theorems of the decomposition.
`phiN_positive` is proved in `CoreModelForm.lean`; `cylinder` in `CoreY.lean`.
-/

open Filter Set Bundle
open scoped Manifold ContDiff Topology

namespace EinsteinSmallDiameter
namespace Existence

open Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

-- The multiplier definitions (`muGen`, …, `IsKernelDhat0`) are in `CoreMultiplierDefs.lean`.


section Core

variable (Y : CoreY)

-- `dxN`, `WN`, `phiN` and `phiN_positive` are in `CoreModelForm.lean`.

/-- **Lemma (core Liouville proposition, Route A gauge).** For `δ < 0`, a smooth
3-form `η` on `ℝ³ × Y` with `𝒟_{𝖳,0}η = 0` (for `φ_N`) and `|η|_{g_{φ_N}} ≤ C(1 + r)^δ` vanishes.
Proof: see the module docstring; the inputs on `Y` are `ricciFlat`, `kato_asd`, `cylinder`,
`barrier_comparison`, `integrable_sq_of_decay` and AH5 (`noL2Harmonic`), and Liouville for bounded
harmonic functions on `ℝ³` (`InnerProductSpace.HarmonicOnNhd.exists_const_forall_eq_of_bounded`).
Infrastructure used inside this proof: the product structure of the Hodge Laplacian
on `ℝ³ × Y` (parallel `dxⁱ`), `Λ⁺` of `Y` spanned by the parallel `Wᵢ`, the regularised Kato
inequality (Tau Ceti has a regularised Kato inequality for sections).
-/
theorem prop_core {δ C : ℝ} (hδ : δ < 0) (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (hker : IsKernelDT0 (phiN Y) η)
    (hdecay : ∀ p, formNorm (phiN Y p) (η p) ≤ C * (1 + Y.ah.r p.2) ^ δ) :
    ∀ p, η p = 0 := by
  -- Step 1, `f = 0`
  obtain ⟨K, hK⟩ := CoreKernel.fN_le_formNorm Y
  obtain ⟨hc, hx, hy, hΔ⟩ := CoreStep1.fN_regular_prodHarmonic' Y hη hker
  have hf0 := prodHarmonic_eq_zero Y (fun x y => CoreKernel.fN Y η (x, y)) hc hx hy hΔ
    (C := |K| * |C|) hδ (by
      intro x y
      have h1 := hK η (x, y)
      have h2 := hdecay (x, y)
      have h0 : 0 ≤ formNorm (phiN Y (x, y)) (η (x, y)) := norm_nonneg _
      have hp : 0 < (1 + Y.ah.r y) ^ δ :=
        Real.rpow_pos_of_pos (by linarith [Y.ah.r_nonneg y]) _
      have h3 : K * formNorm (phiN Y (x, y)) (η (x, y)) ≤
          |K| * formNorm (phiN Y (x, y)) (η (x, y)) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) h0
      have h4 : C * (1 + Y.ah.r y) ^ δ ≤ |C| * (1 + Y.ah.r y) ^ δ :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hp.le
      have h5 : |K| * formNorm (phiN Y (x, y)) (η (x, y)) ≤ |K| * (|C| * (1 + Y.ah.r y) ^ δ) :=
        mul_le_mul_of_nonneg_left (h2.trans h4) (abs_nonneg K)
      show |CoreKernel.fN Y η (x, y)| ≤ |K| * |C| * (1 + Y.ah.r y) ^ δ
      nlinarith)
  have h1 : ∀ p, transport3 (phiN Y p) pi1 (η p) = 0 := fun p =>
    CoreKernel.pi1_eq_zero_of_fN Y η p (hf0 p.1 p.2)
  -- Step 1, `α = 0`
  have h7 := CorePi7.core_pi7_zero' Y hδ hη hker hdecay h1
  -- Steps 2-5
  obtain ⟨hA, hB, hC, hasd⟩ := CoreStep2.core_step2' Y hδ hη hker hdecay h1 h7
  have hN : ∀ i x, CoreProduct.sliceY Y (CoreProduct.contractX Y i η) x = 0 := by
    intro i x
    obtain ⟨ν, C', hcl, hco, hasdν, hdec, heq⟩ :=
      CoreStep3.core_step3' Y hδ hη hker hdecay hasd ⟨hA, hB, hC⟩ i
    have hν := CoreAsd.asd_liouville' Y ν hcl hco hasdν hδ hdec
    rw [heq x, hν]
    rfl
  intro p
  exact CoreKernel.eq_zero_of_components Y η p (hA p) (fun i j => by rw [hB i j p.1]; rfl)
    (fun i => by rw [hN i p.1]; rfl) (by rw [hC p.1]; rfl)

/-- **Lemma (core Liouville proposition for gauge pairs, gauge-free).** For `δ < 0`, a smooth vector
field `V` and a smooth function `u` on `ℝ³ × Y` with `𝔻̂₀(V,u) = 0` (for `φ_N`) and
`|V|_{g} + |u| ≤ C(1+r)^δ` vanish. Proof: `d*curl V = 0` and `2 curl V = 4 du` give `Δu = 0`;
`cylinder` with `u²` gives `u = 0`; then `dV♭ ∈ Ω²₁₄`, `V♭` harmonic, Bochner with `ricciFlat`
(`½Δ|V|² = |∇V|²`), `cylinder`. -/
theorem prop_corevector {δ C : ℝ} (hδ : δ < 0)
    (V : (p : E3 × Y.ah.Y) → TangentSpace 𝓘₇ p) (u : E3 × Y.ah.Y → ℝ)
    (hV : ContMDiff 𝓘₇ (𝓘(ℝ, E7)).tangent ∞ (fun p => (⟨p, V p⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y))))
    (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) (hker : IsKernelDhat0 (phiN Y) V u)
    (hdecay : ∀ p, ‖(frame (phiN Y p) : E7 ≃L[ℝ] E7) (V p)‖ + |u p| ≤
      C * (1 + Y.ah.r p.2) ^ δ) :
    (∀ p, V p = 0) ∧ ∀ p, u p = 0 := by
  have huz := prodHarmonic_eq_zero Y (fun x y => u (x, y)) hu.continuous
    (fun y => CoreProduct.contDiff_slice_x Y hu y) (fun x => CoreProduct.contMDiff_slice_y Y hu x)
    (CoreStep1.corevector_u_prodHarmonic' Y V u hV hu hker) (C := C) hδ (fun x y => by
      have h := hdecay (x, y)
      have h0 := norm_nonneg ((frame (phiN Y (x, y)) : E7 ≃L[ℝ] E7) (V (x, y)))
      show |u (x, y)| ≤ C * (1 + Y.ah.r y) ^ δ
      linarith)
  have hu0 : ∀ p, u p = 0 := fun p => huz p.1 p.2
  exact ⟨CoreVectorV.corevector_V_zero' Y hδ V u hV hu hker hdecay hu0, hu0⟩

end Core

end Existence
end EinsteinSmallDiameter
