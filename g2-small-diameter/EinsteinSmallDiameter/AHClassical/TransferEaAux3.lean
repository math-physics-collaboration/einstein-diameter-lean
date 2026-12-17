import EinsteinSmallDiameter.AHClassical.ToDataDefs

/-!
# Part 3: lemma E4 (`gen_param`)

`gen Q j (param z) = d param_z (Xgen j z)`. Hypotheses D9 (`Ls_spec`) and D9' (`hasDerivAt_Ls`) are taken
as explicit arguments.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter.AHClassical.TransferEaAux3

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Q : AtiyahHitchinClassical)

theorem Ls_zero (j : Fin 3) (z : C2) : Ls j 0 z = z := by
  simp [Ls]

theorem isOpen_principal : IsOpen {z : C2 | Real.pi < sqNorm z} := by
  have : Continuous sqNorm := by
    unfold sqNorm
    fun_prop
  exact isOpen_lt continuous_const this

theorem gen_param
    (Ls_spec : ∀ (j : Fin 3) (s : ℝ), ∃ L : C2 →L[ℝ] C2, (∀ z, L z = Ls j s z) ∧
      (∀ z, sqNorm (L z) = sqNorm z) ∧
      (∀ z, L (Complex.I • z) = Complex.I • L z) ∧ (∀ z, L (Jq z) = Jq (L z)) ∧
      ∀ z, xh (L z) = Matrix.mulVec ((rotSO3 j s : SO3) : Matrix (Fin 3) (Fin 3) ℝ) (xh z))
    (hasDerivAt_Ls : ∀ (j : Fin 3) (z : C2), HasDerivAt (fun s ↦ Ls j s z) (Xgen j z) 0)
    {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) :
    gen Q j (Q.param z) = mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z (Xgen j z) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, C2) 𝓘₄ Q.param z :=
    (Q.param_smooth.contMDiffAt (isOpen_principal.mem_nhds hz)).mdifferentiableAt (by simp)
  have hf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, C2) (fun s ↦ Ls j s z) 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Xgen j z)) := by
    rw [hasMFDerivAt_iff_hasFDerivAt]
    exact (hasDerivAt_Ls j z).hasFDerivAt
  have hmd0 : MDifferentiableAt 𝓘(ℝ, C2) 𝓘₄ Q.param (Ls j 0 z) := by
    rw [Ls_zero]; exact hmd
  have hc := hmd0.hasMFDerivAt.comp (0 : ℝ) hf
  have heq : (fun s : ℝ ↦ Q.rot (rotSO3 j s) (Q.param z)) = Q.param ∘ fun s ↦ Ls j s z := by
    funext s
    obtain ⟨L, hL1, hL2, hL3, hL4, hL5⟩ := Ls_spec j s
    have := Q.param_rot L (rotSO3 j s) hL2 hL3 hL4 hL5 z hz
    simp only [Function.comp]
    rw [← this, hL1]
  unfold gen
  rw [heq, hc.mfderiv]
  have h1 : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Xgen j z)) (1 : ℝ) = Xgen j z := by simp
  show (mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param (Ls j 0 z))
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Xgen j z)) (1 : ℝ)) = _
  rw [h1, Ls_zero]

end EinsteinSmallDiameter.AHClassical.TransferEaAux3
