import EinsteinSmallDiameter.Assembly.FormMetric
import EinsteinSmallDiameter.Assembly.EinsteinAux
import EinsteinSmallDiameter.NearlyParallel.Statement

/-!
# From L2's conclusion to L1's hypothesis package


L2 (`Existence.IsNearlyParallelCorrection`) produces a smooth positive 3-form `φ'` with
`dφ' = τ₀ Θ(φ')`, where `Θ` is the pointwise map of `Existence/Pointwise.lean`. L1
(`NearlyParallel.NearlyParallelG2`) asks for an orientation, `G₂` frames for the ambient metric and
`dφ' = τ₀ ⋆φ'` with Tau Ceti's Hodge star. With the ambient metric `g_{φ'}` (`formMetricOf`) the
bridge is pointwise `G₂` algebra (lemma `exists_nearlyParallelG2`); then L1 gives
`Ric = (3/8) τ₀² g_{φ'}` (`ricci_formMetricOf`, proved from the lemma and L1).

Also (not on the critical path): constant rescaling of a nearly parallel
structure, `φ ↦ c³φ`, `τ₀ ↦ τ₀/c` (lemmas `isPositive_smul_cube`, `Theta_smul_cube`).
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Bundle

namespace EinsteinSmallDiameter
namespace Assembly

open Existence

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]

/-- The frame basis of `T_xM` attached to the chosen frame of `φ x`. -/
noncomputable def frameBasisT (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3) (x : M) :
    Module.Basis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x) :=
  frameBasis (frame (atPoint (k := 3) φ x))

set_option maxRecDepth 8000 in
/-- **A2 + A3.** Let `φ` be a smooth 3-form on `M`, positive at every point, with
`dφ = τ₀ Θ(φ)` pointwise (L2's form of the nearly parallel equation). With the metric `g_φ`
installed as the ambient metric, `φ` is a nearly parallel `G₂`-structure in the sense of L1
(`NearlyParallel.NearlyParallelG2`) with the same `τ₀` and the same form.

Proof plan: (A2) orientation: `o_x` = the orientation of the basis `(frame (φ x))⁻¹ e_i` reversed
(`vol = −e⁰¹²³⁴⁵⁶`, see `NearlyParallel.IsG2Frame`); it is locally constant in charts
because positive forms near `φ x` have frames near `frame (φ x)` (`Existence.exists_local_frame`),
so it defines a `TauCeti.Manifold.Orientation`. The basis `b_i = (frame (φ x))⁻¹ e_i` is
`g_φ`-orthonormal (`formInner_apply`) and `φ x (b_i, b_j, b_k) = φ₀(e_i,e_j,e_k) = G2.phiC i j k`
(`Existence.stdPhi_eq_phi0`, `frame_spec`). (A3) `Θ(φ x) = ⋆_{g_φ, o} (φ x)`: in the frame `b` both
are `ψ₀` (`Existence.Theta_eq_pullAlt`, `stdPsi_eq_psi0`, and the Hodge star of `φ₀` in an oriented
orthonormal frame, `G2/StandardCoeff.lean`); `TauCeti.RoughForm.hodgeStar` is computed pointwise
in an oriented orthonormal basis. Then `eqn` is `heq` rewritten with `atPoint`. -/
theorem exists_nearlyParallelG2 (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3)
    (hφ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ) (hpos : ∀ x, IsPositive (φ x)) (τ₀ : ℝ)
    (heq : ∀ x, atPoint (k := 4) (TauCeti.mextDeriv φ) x = τ₀ • Theta (φ x)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x) :=
      ⟨(formMetricOf φ hφ hpos).toRiemannianMetric⟩
    ∃ P : NearlyParallel.NearlyParallelG2 M, P.φ.val = φ ∧ P.τ₀ = τ₀ := by
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x) :=
    ⟨(formMetricOf φ hφ hpos).toRiemannianMetric⟩
  obtain ⟨o, ho⟩ := exists_orientation φ hφ hpos
  have hon : ∀ x, Orthonormal ℝ (E := TangentSpace 𝓘(ℝ, E7) x) (frameBasisT φ x) := by
    intro x
    have hin : ∀ u v : TangentSpace 𝓘(ℝ, E7) x, inner ℝ u v =
        formInner (atPoint (k := 3) φ x) u v := fun u v => rfl
    refine orthonormal_iff_ite.2 fun i j => ?_
    refine (hin _ _).trans ?_
    show inner ℝ (frame (atPoint (k := 3) φ x) (frameBasis (frame (atPoint (k := 3) φ x)) i))
      (frame (atPoint (k := 3) φ x) (frameBasis (frame (atPoint (k := 3) φ x)) j)) = _
    rw [frameBasis_apply, frameBasis_apply]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    have := orthonormal_iff_ite.1 G2.eb.orthonormal i j
    simpa [G2.eb_apply] using this
  have hb : ∀ x, ∃ b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x),
      b.toBasis = frameBasisT φ x := fun x =>
    ⟨(frameBasisT φ x).toOrthonormalBasis (hon x),
      Module.Basis.toBasis_toOrthonormalBasis _ _⟩
  have hfr : ∀ x, ∃ b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x),
      b.toBasis = frameBasisT φ x ∧ NearlyParallel.IsG2Frame M o φ x b := by
    intro x
    obtain ⟨b, hbx⟩ := hb x
    refine ⟨b, hbx, ?_, ?_⟩
    · rw [ho x, hbx]
      exact (neg_neg (frameBasisT φ x).orientation).symm
    · intro i j k
      have hbi : ∀ i, (b i : TangentSpace 𝓘(ℝ, E7) x) =
          (frame (atPoint (k := 3) φ x)).symm (E7.e i) := fun i => by
        rw [← OrthonormalBasis.coe_toBasis, hbx]
        exact frameBasis_apply _ _
      have hA : atPoint (k := 3) φ x =
          pullAlt ((frame (atPoint (k := 3) φ x) : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi :=
        frame_spec (hpos x)
      have h1 : (atPoint (k := 3) φ x) ![b i, b j, b k] =
          stdPhi (fun m => (frame (atPoint (k := 3) φ x)) (![b i, b j, b k] m)) :=
        congrArg (fun ξ : Alt 3 => ξ ![b i, b j, b k]) hA
      have h2 : (fun m => (frame (atPoint (k := 3) φ x)) (![b i, b j, b k] m)) =
          ![E7.e i, E7.e j, E7.e k] := by
        funext m; fin_cases m <;> simp [hbi]
      exact h1.trans (by rw [h2, stdPhi_eq_phi0, G2.phi0_e])
  refine ⟨⟨o, ⟨φ, hφ.mem_smoothBundleForms⟩, τ₀, fun x => ?_, ?_⟩, rfl, rfl⟩
  · obtain ⟨b, -, hb2⟩ := hfr x
    exact ⟨b, hb2⟩
  · funext x
    obtain ⟨b, hbx, hb2⟩ := hfr x
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    refine Module.Basis.ext_alternating b.toBasis fun v _ => ?_
    have hv : (fun i => b.toBasis (v i)) = ![b (v 0), b (v 1), b (v 2), b (v 3)] := by
      funext i; fin_cases i <;> simp
    have hbi : ∀ i, (b i : TangentSpace 𝓘(ℝ, E7) x) =
        (frame (atPoint (k := 3) φ x)).symm (E7.e i) := fun i => by
      rw [← OrthonormalBasis.coe_toBasis, hbx]
      exact frameBasis_apply _ _
    have hL := congrArg (fun ξ : Alt 4 => ξ ![b (v 0), b (v 1), b (v 2), b (v 3)]) (heq x)
    have h2 : (fun m => (frame (atPoint (k := 3) φ x))
        (![b (v 0), b (v 1), b (v 2), b (v 3)] m)) =
        ![E7.e (v 0), E7.e (v 1), E7.e (v 2), E7.e (v 3)] := by
      funext m; fin_cases m <;> simp [hbi]
    have hT : Theta (atPoint (k := 3) φ x) ![b (v 0), b (v 1), b (v 2), b (v 3)] =
        G2.psiC (v 0) (v 1) (v 2) (v 3) := by
      show stdPsi (fun m => (frame (atPoint (k := 3) φ x))
        (![b (v 0), b (v 1), b (v 2), b (v 3)] m)) = _
      rw [h2, stdPsi_eq_psi0, G2.psi0_e]
    have hH := NearlyParallel.hodgeStar_g2Frame o φ x b hb2 (v 0) (v 1) (v 2) (v 3)
    rw [hv]
    have key : (atPoint (k := 4) (TauCeti.mextDeriv φ) x)
        ![b (v 0), b (v 1), b (v 2), b (v 3)] =
        τ₀ * (TauCeti.RoughForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ x)
          ![b (v 0), b (v 1), b (v 2), b (v 3)] := by
      rw [hH]
      refine hL.trans ?_
      show τ₀ * (Theta (atPoint (k := 3) φ x) _) = _
      rw [hT]
      rfl
    exact key

/-- **Node A8 (L1 applied).** Under the hypotheses of `exists_nearlyParallelG2` and `τ₀ ≠ 0`,
the metric `g_φ` satisfies `Ric = (3/8) τ₀² g_φ`.

Proof: `exists_nearlyParallelG2` and L1's `NearlyParallel.ricci_eq_of_nearlyParallel`; the
regularity instance is `Bundle.instIsContMDiffRiemannianBundle`. -/
theorem ricci_formMetricOf [T2Space M] (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3)
    (hφ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ) (hpos : ∀ x, IsPositive (φ x)) {τ₀ : ℝ}
    (hτ : τ₀ ≠ 0) (heq : ∀ x, atPoint (k := 4) (TauCeti.mextDeriv φ) x = τ₀ • Theta (φ x))
    (x : M) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x) :=
        ⟨(formMetricOf φ hφ hpos).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E7) M).ricciTensor x =
        ((3 / 8) * τ₀ ^ 2) • innerₗ (TangentSpace 𝓘(ℝ, E7) x)) := by
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x) :=
    ⟨(formMetricOf φ hφ hpos).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E7) ∞ E7 (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x) :=
    Bundle.instIsContMDiffRiemannianBundle (formMetricOf φ hφ hpos)
  obtain ⟨P, -, hPτ⟩ := exists_nearlyParallelG2 φ hφ hpos τ₀ heq
  have h := NearlyParallel.ricci_eq_of_nearlyParallel P (hPτ ▸ hτ) x
  rw [hPτ] at h
  exact h

/-- Rescaling a frame: `c • A` as a continuous linear equivalence, for `c > 0`. -/
noncomputable def scaleEquiv (A : E7 ≃L[ℝ] E7) {c : ℝ} (hc : 0 < c) : E7 ≃L[ℝ] E7 :=
  A.trans (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 c hc.ne'))

theorem scaleEquiv_apply (A : E7 ≃L[ℝ] E7) {c : ℝ} (hc : 0 < c) (v : E7) :
    scaleEquiv A hc v = c • A v := by
  simp [scaleEquiv]

/-- `(cA)^*ξ = c^k A^*ξ` for a `k`-form. -/
theorem pullAlt_scaleEquiv {k : ℕ} (A : E7 ≃L[ℝ] E7) {c : ℝ} (hc : 0 < c) (ξ : Alt k) :
    pullAlt (scaleEquiv A hc : E7 →L[ℝ] E7) ξ = c ^ k • pullAlt (A : E7 →L[ℝ] E7) ξ := by
  ext v
  simp only [pullAlt_apply, ContinuousLinearEquiv.coe_coe, scaleEquiv_apply]
  have := ξ.toContinuousMultilinearMap.map_smul_univ (fun _ => c) (fun i => A (v i))
  simpa using this

/-- **Lemma (form rescaling, optional).** `c³ ω` is positive if `ω` is and `c > 0`.

Proof: `ω = A^*φ₀` gives `c³ω = (c A)^*φ₀` (`Existence.pullAlt`, trilinearity:
`ContinuousMultilinearMap.map_smul_univ`-type lemma for `compContinuousLinearMap`). -/
theorem isPositive_smul_cube {w : Alt 3} (hw : IsPositive w) {c : ℝ} (hc : 0 < c) :
    IsPositive (c ^ 3 • w) := by
  obtain ⟨A, rfl⟩ := hw
  exact ⟨scaleEquiv A hc, by rw [pullAlt_scaleEquiv]⟩

/-- **Lemma (form rescaling, optional).** `Θ(c³ ω) = c⁴ Θ(ω)` for positive `ω`, `c > 0`; hence
`dφ = τ₀Θ(φ)` implies `d(c³φ) = (τ₀/c) Θ(c³φ)` (linearity of `TauCeti.mextDeriv`).

Proof: frame independence (`Existence.Theta_eq_pullAlt`) with the frame `c A` of `c³ω`, and
`(cA)^*ψ₀ = c⁴ A^*ψ₀`. -/
theorem Theta_smul_cube {w : Alt 3} (hw : IsPositive w) {c : ℝ} (hc : 0 < c) :
    Theta (c ^ 3 • w) = c ^ 4 • Theta w := by
  obtain ⟨A, rfl⟩ := hw
  have h : c ^ 3 • pullAlt (A : E7 →L[ℝ] E7) stdPhi =
      pullAlt (scaleEquiv A hc : E7 →L[ℝ] E7) stdPhi := by
    rw [pullAlt_scaleEquiv]
  rw [h, Theta_eq_pullAlt, Theta_eq_pullAlt, pullAlt_scaleEquiv]

end Assembly
end EinsteinSmallDiameter
