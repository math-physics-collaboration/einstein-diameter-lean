import EinsteinSmallDiameter.AHL2.AnalysisLeaves

/-!
# Proof of lemma IN5: `P ≡ 0` implies `β = 0` on the principal set
-/

open scoped ContDiff Manifold ComplexConjugate
open Bundle

namespace EinsteinSmallDiameter.AHL2.InvarianceIN5Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {G : AtiyahHitchinGeometry}

theorem beta_zero (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (h : ∀ z : C2, Real.pi < sqNorm z → Pform G β z = 0) {y : G.Y} (hy : Real.pi < G.r y) :
    β.val y = 0 := by
  obtain ⟨z, hz, rfl⟩ := G.param_surj y hy
  have hl : IsLocalDiffeomorphAt 𝓘(ℝ, C2) 𝓘₄ ∞ G.param z := G.param_localDiffeo ⟨z, hz⟩
  let D := hl.mfderivToContinuousLinearEquiv (by simp)
  have hD : ∀ a, D a = mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z a := fun a => rfl
  have hP := h z hz
  ext m
  have key : ∀ i, ∃ a : C2, mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z a = m i :=
    fun i => ⟨D.symm (m i), by rw [← hD]; simp⟩
  choose a ha using key
  have e : m = fun i => mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z (a i) := by
    funext i; exact (ha i).symm
  have := congrArg (fun φ : C2 [⋀^Fin 2]→L[ℝ] ℝ => φ a) hP
  rw [e]
  exact this

end EinsteinSmallDiameter.AHL2.InvarianceIN5Aux1
