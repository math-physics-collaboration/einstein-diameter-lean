import EinsteinSmallDiameter.AHClassical.ToDataDefs
import EinsteinSmallDiameter.AHClassical.ModelLeaves
import EinsteinSmallDiameter.AHClassical.TransferEaAux4
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Lemma E5 (`dxiFlat_frame`)

Route: `mpullback param (dξ^♭) z = d(mpullback param ξ^♭) z` (TauCeti `mpullback_mextDeriv_at`); on the model
space `mextDeriv = extDeriv` (TauCeti `mextDeriv_eq_extDeriv`); near `z`, `param^* ξ^♭` equals the explicit flat
one-form `psi (xiFlatT j)` (E4 at nearby points, `TransferEaAux4.inner_dparam_eq` from E1); Mathlib
`extDeriv_apply` for `psi h` (differentiable from D6'). Lemmas E0, E1, E4 are explicit hypotheses.

Reusable: `psi h` (flat one-form on `ℂ²` with values `h z w`, `h z` linear), `psi_apply`,
`psi_differentiableAt`, `extDeriv_psi` (`d psi(v, w) = ∂_v h(·, w) − ∂_w h(·, v)`).
-/

open scoped ContDiff Manifold Topology
open Bundle

namespace EinsteinSmallDiameter.AHClassical.TransferE5Aux1

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The real coordinate functionals of `ℂ²`, dual to `basis`. -/
noncomputable def crd : Fin 4 → C2 →L[ℝ] ℝ :=
  ![Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ), Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ),
    Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ), Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)]

theorem sum_crd (v : C2) : ∑ b, crd b v • basis b = v := by
  rw [Fin.sum_univ_four]
  conv_rhs => rw [TransferEaAux4.decomp v]
  simp [crd]

/-- The flat one-form on `ℂ²` with values `h z w` (for `h z` linear). -/
noncomputable def psi (h : C2 → C2 → ℝ) (z : C2) : C2 [⋀^Fin 1]→L[ℝ] ℝ :=
  ∑ b, h z (basis b) • ContinuousAlternatingMap.ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (crd b)

theorem psi_apply (h : C2 → C2 → ℝ) (hadd : ∀ z u v, h z (u + v) = h z u + h z v)
    (hsmul : ∀ z (r : ℝ) v, h z (r • v) = r * h z v) (z : C2) (u : Fin 1 → C2) :
    psi h z u = h z (u 0) := by
  have hlin : ∀ s : Finset (Fin 4), ∀ c : Fin 4 → ℝ,
      h z (∑ b ∈ s, c b • basis b) = ∑ b ∈ s, c b * h z (basis b) := by
    intro s c
    induction s using Finset.induction_on with
    | empty =>
      have := hsmul z 0 0
      simp only [zero_smul, zero_mul] at this
      simpa using this
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, hsmul, ih]
  conv_rhs => rw [← sum_crd (u 0)]
  rw [hlin]
  simp only [psi, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem psi_differentiableAt (h : C2 → C2 → ℝ) (z : C2)
    (hd : ∀ b, DifferentiableAt ℝ (fun z' ↦ h z' (basis b)) z) : DifferentiableAt ℝ (psi h) z := by
  unfold psi
  have : (fun z' ↦ ∑ b, h z' (basis b) • ContinuousAlternatingMap.ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (crd b)) =
      ∑ b, fun z' ↦ h z' (basis b) • ContinuousAlternatingMap.ofSubsingleton ℝ C2 ℝ (0 : Fin 1) (crd b) := by
    funext z'; simp
  rw [this]
  exact DifferentiableAt.sum fun b _ => (hd b).smul_const _

theorem extDeriv_psi (h : C2 → C2 → ℝ) (hadd : ∀ z u v, h z (u + v) = h z u + h z v)
    (hsmul : ∀ z (r : ℝ) v, h z (r • v) = r * h z v) (z : C2)
    (hd : ∀ b, DifferentiableAt ℝ (fun z' ↦ h z' (basis b)) z) (v w : C2) :
    extDeriv (psi h) z ![v, w] = fderiv ℝ (fun z' ↦ h z' w) z v - fderiv ℝ (fun z' ↦ h z' v) z w := by
  rw [extDeriv_apply (psi_differentiableAt h z hd), Fin.sum_univ_two]
  have e0 : (fun x ↦ psi h x (Fin.removeNth 0 ![v, w])) = fun z' ↦ h z' w := by
    funext x; rw [psi_apply h hadd hsmul]; rfl
  have e1 : (fun x ↦ psi h x (Fin.removeNth 1 ![v, w])) = fun z' ↦ h z' v := by
    funext x; rw [psi_apply h hadd hsmul]; rfl
  simp only [e0, e1]
  simp [sub_eq_add_neg]

theorem xiFlatT_add (j : Fin 3) (z u v : C2) : xiFlatT j z (u + v) = xiFlatT j z u + xiFlatT j z v :=
  TransferEaAux4.gT_add_right _ _ _ _

theorem xiFlatT_smul (j : Fin 3) (z : C2) (r : ℝ) (v : C2) : xiFlatT j z (r • v) = r * xiFlatT j z v :=
  TransferEaAux4.gT_smul_right _ _ _ _

theorem isOpen_U : IsOpen {z : C2 | Real.pi < sqNorm z} := by
  have : Continuous sqNorm := by unfold sqNorm; fun_prop
  exact isOpen_lt continuous_const this

variable (Q : AtiyahHitchinClassical)

/-- Near a principal point, `param^*(ξ_j^♭)` is the explicit one-form `ξ̃_j^♭ = gT(Xgen_j, ·)`. -/
theorem mpullback_xiFlatR_eventuallyEq (j : Fin 3)
    (hE1 : ∀ {z : C2}, Real.pi < sqNorm z → pullMetric Q.param z = gTmat z)
    (hE4 : ∀ {z : C2}, Real.pi < sqNorm z →
      gen Q j (Q.param z) = mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z (Xgen j z))
    {z : C2} (hz : Real.pi < sqNorm z) :
    (TauCeti.mpullback 𝓘(ℝ, C2) 𝓘₄ Q.param (xiFlatR Q j) : C2 → C2 [⋀^Fin 1]→L[ℝ] ℝ) =ᶠ[𝓝 z]
      psi (xiFlatT j) := by
  filter_upwards [isOpen_U.mem_nhds hz] with z' hz'
  ext u
  refine (?_ : _ = xiFlatT j z' (u 0)).trans (psi_apply _ (xiFlatT_add j) (xiFlatT_smul j) z' u).symm
  rw [TauCeti.mpullback_apply]
  simp only [xiFlatR, ContinuousAlternatingMap.ofSubsingleton_apply_apply, innerSL_apply_apply]
  rw [hE4 hz']
  exact TransferEaAux4.inner_dparam_eq Q hz' hE1 (Xgen j z') (u 0)

/-- **E5, general vectors.** `dξ_j^♭(d param v, d param w) = dξ̃_j^♭(v, w)` at a principal point. -/
theorem mextDeriv_xiFlatR_dparam (j : Fin 3) (hE0 : TauCeti.IsSmoothForm 𝓘₄ ∞ (xiFlatR Q j))
    (hE1 : ∀ {z : C2}, Real.pi < sqNorm z → pullMetric Q.param z = gTmat z)
    (hE4 : ∀ {z : C2}, Real.pi < sqNorm z →
      gen Q j (Q.param z) = mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z (Xgen j z))
    {z : C2} (hz : Real.pi < sqNorm z) (v w : C2) :
    TauCeti.mextDeriv (xiFlatR Q j) (Q.param z)
        ![mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z v, mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z w] = dxiT j z v w := by
  have hf : ContMDiffAt 𝓘(ℝ, C2) 𝓘₄ 2 Q.param z :=
    (Q.param_smooth.contMDiffAt (isOpen_U.mem_nhds hz)).of_le (by simp)
  have hφ := ((hE0.contMDiff (Q.param z)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
  have key := TauCeti.mpullback_mextDeriv_at hf hφ
  refine (TauCeti.mpullback_apply_pair Q.param (TauCeti.mextDeriv (xiFlatR Q j)) z v w).symm.trans ?_
  rw [key, TauCeti.mextDeriv_eq_extDeriv,
    (mpullback_xiFlatR_eventuallyEq Q j hE1 hE4 hz).extDeriv_eq]
  have hd : ∀ b, DifferentiableAt ℝ (fun z' ↦ xiFlatT j z' (basis b)) z := fun b =>
    ((ModelLeaves.contDiffAt_model hz j 0 (basis b)).2.2).differentiableAt (by norm_num)
  exact extDeriv_psi _ (xiFlatT_add j) (xiFlatT_smul j) z hd v w

/-- **Lemma E5** (`dxiFlat_frame`), with E0, E1, E4 as hypotheses. -/
theorem dxiFlat_frame' (j : Fin 3) (hE0 : TauCeti.IsSmoothForm 𝓘₄ ∞ (xiFlatR Q j))
    (hE1 : ∀ {z : C2}, Real.pi < sqNorm z → pullMetric Q.param z = gTmat z)
    (hE4 : ∀ {z : C2}, Real.pi < sqNorm z →
      gen Q j (Q.param z) = mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z (Xgen j z))
    {z : C2} (hz : Real.pi < sqNorm z) (a b : Fin 4) :
    TauCeti.mextDeriv (xiFlatR Q j) (Q.param z) ![frameY Q z a, frameY Q z b] =
      dxiT j z (fT a z) (fT b z) :=
  mextDeriv_xiFlatR_dparam Q j hE0 hE1 hE4 hz (fT a z) (fT b z)

end EinsteinSmallDiameter.AHClassical.TransferE5Aux1
