import EinsteinSmallDiameter.AHClassical.ToDataDefs
import EinsteinSmallDiameter.AHClassical.ModelLeaves
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Lemma E9 (`W_closed_principal`): `dW_i = 0` at principal points

Route (no chart computation on `Y`):
1. `y = param z` with `π < |z|²` (`param_surj`).
2. Naturality at `z` (`TauCeti.mpullback_mextDeriv_at`): `param^*(dW)(z) = d(param^*W)(z)`.
3. On the model space `d = extDeriv` (`TauCeti.mextDeriv_eq_extDeriv`). If `ψ = param^*W` is not differentiable at
   `z`, `extDeriv ψ z = 0` by the junk value; otherwise on basis vectors `extDeriv ψ z (e_a, e_b, e_c)` is the cyclic
   sum of `fderiv` of `y ↦ ψ y (e_b, e_c) = pullW W param y b c`, which equals `WT i y e_b e_c` near `z`
   (E8, taken as hypothesis), so it vanishes by D6 `dWT_zero`. An alternating map vanishing on basis vectors is zero.
4. `d(param)_z` is onto (`param_localDiffeo`), so `dW(param z) = 0`.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter.AHClassical.TransferE9Aux1

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The real basis `(1,0), (i,0), (0,1), (0,i)` of `ℂ²` as a `Module.Basis`. -/
noncomputable def bE9 : Module.Basis (Fin 4) ℝ C2 :=
  (Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv

theorem bE9_apply (a : Fin 4) : bE9 a = basis a := by
  fin_cases a <;> simp [bE9, basis, Module.Basis.prod_apply] <;> rfl

theorem isOpen_principalE9 : IsOpen {z : C2 | Real.pi < sqNorm z} := by
  have : Continuous sqNorm := by
    unfold sqNorm
    fun_prop
  exact isOpen_lt continuous_const this

/-- An alternating three-form on `ℂ²` vanishing on all triples of basis vectors is zero. -/
theorem alt3_eq_zero (A : C2 [⋀^Fin 3]→L[ℝ] ℝ)
    (h : ∀ a b c : Fin 4, A ![basis a, basis b, basis c] = 0) : A = 0 := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine bE9.ext_alternating fun v _ => ?_
  have hv : (fun i => bE9 (v i)) = ![basis (v 0), basis (v 1), basis (v 2)] := by
    funext i
    fin_cases i <;> simp [bE9_apply]
  change A (fun i => bE9 (v i)) = (0 : C2 [⋀^Fin 3]→L[ℝ] ℝ) (fun i => bE9 (v i))
  rw [hv]
  simpa using h (v 0) (v 1) (v 2)

/-- The coordinate part: a two-form field on `ℂ²` whose basis coefficients agree near `z` with those of the
explicit triple `W̃_i` has zero exterior derivative at `z` (D6). -/
theorem extDeriv_eq_zero_of_coeff {ψ : C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ} {z : C2} (hz : Real.pi < sqNorm z)
    (i : Fin 3)
    (hev : ∀ b c : Fin 4,
      (fun y => ψ y ![basis b, basis c]) =ᶠ[nhds z] fun y => WT i y (basis b) (basis c)) :
    extDeriv ψ z = 0 := by
  apply alt3_eq_zero
  intro a b c
  by_cases hd : DifferentiableAt ℝ ψ z
  · rw [TauCeti.extDeriv_apply_triple, ← fderiv_continuousAlternatingMap_apply_const_apply hd,
      ← fderiv_continuousAlternatingMap_apply_const_apply hd,
      ← fderiv_continuousAlternatingMap_apply_const_apply hd,
      (hev b c).fderiv_eq, (hev a c).fderiv_eq, (hev a b).fderiv_eq]
    exact ModelLeaves.dWT_zero hz i _ _ _
  · simp [TauCeti.extDeriv_apply_triple, fderiv_zero_of_not_differentiableAt hd]

/-- **E9**, with the sibling lemma E8 (`pullW_eq`) as hypothesis. -/
theorem W_closed_principal' (Q : AtiyahHitchinClassical)
    (hE8 : ∀ {z : C2}, Real.pi < sqNorm z → ∀ i : Fin 3, pullW (Wcl Q i) Q.param z = WTmat i z)
    (i : Fin 3) {y : Q.Y} (hy : Real.pi < Q.r y) :
    TauCeti.mextDeriv (Wcl Q i).val y = 0 := by
  obtain ⟨z, hz, rfl⟩ := Q.param_surj y hy
  have hU : {z : C2 | Real.pi < sqNorm z} ∈ nhds z := isOpen_principalE9.mem_nhds hz
  have hf : ContMDiffAt 𝓘(ℝ, C2) 𝓘₄ 2 Q.param z :=
    (Q.param_smooth.contMDiffAt hU).of_le (by simp)
  have hnat := TauCeti.mpullback_mextDeriv_at hf
    (((Wcl Q i).contMDiff (Q.param z)).of_le (by simp))
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z) := by
    obtain ⟨A, hA⟩ := (Q.param_localDiffeo ⟨z, hz⟩).isInvertible_mfderiv (by simp)
    rw [← hA]
    exact A.surjective
  have hdψ : TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, C2) 𝓘₄ Q.param (Wcl Q i).val) z = 0 := by
    rw [TauCeti.mextDeriv_eq_extDeriv]
    refine extDeriv_eq_zero_of_coeff hz i fun b c => ?_
    filter_upwards [hU] with y hy
    exact (TauCeti.mpullback_apply_pair (I := 𝓘(ℝ, C2)) (I' := 𝓘₄) Q.param (Wcl Q i).val y
      (basis b) (basis c)).trans (congrFun (congrFun (hE8 hy i) b) c)
  ext v
  choose w hw using fun k => hsurj (v k)
  have h1 := congrArg (fun A => A w) (hnat.trans hdψ)
  simp only [TauCeti.mpullback_apply, hw] at h1
  simpa using h1

end EinsteinSmallDiameter.AHClassical.TransferE9Aux1
