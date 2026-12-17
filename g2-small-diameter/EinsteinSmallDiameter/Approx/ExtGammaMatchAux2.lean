import EinsteinSmallDiameter.Approx.ExtGammaMatchAux1
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# `ExtGammaMatchAux2`: the primitive `β_Ψ`, `Ψ_P`, `Ψ_L` as pull-backs of forms on `ℂ²`

The forms of `ExtGammaDefs` (`endBetaPsi`, `endPsiP`, `endPsiL`) on `W = E3 × ℂ²` are pull-backs by `snd` of the forms
`bt`, `psiP2`, `psiL2` on `ℂ²` built from the explicit covector fields `xiL` (`ξ_k^♭`) and `iwL` (`ι_{ξ_a}W_b`) of
`ExtGammaMatchAux1`; `extDeriv_endBetaPsi` reduces `d` on `W` to `d` on `ℂ²`.  Also the generic criterion
`alt3_eq_zero` (a 3-form on `ℂ²` vanishing on the sorted triples of a basis vanishes).
-/

open scoped ContDiff ComplexConjugate
namespace EinsteinSmallDiameter
namespace Approx
namespace ExtGammaMatch
open Construction Nil AHEndModel EndDefs AHEndAux

/-- a covector as an alternating map of degree one on `ℂ²` -/
noncomputable def al1C (u : C2 →L[ℝ] ℝ) : C2 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ C2 ℝ (0 : Fin 1) u

/-- `u ∧ v` on `ℂ²` -/
noncomputable def wC (u v : C2 →L[ℝ] ℝ) : C2 [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 1) (al1C u) (al1C v)

theorem wC_apply (u v : C2 →L[ℝ] ℝ) (a b : C2) : wC u v ![a, b] = u a * v b - u b * v a := by
  simp [wC, al1C]

theorem differentiableAt_wC {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {f g : X → C2 →L[ℝ] ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun w => wC (f w) (g w)) x := by
  have hc : Differentiable ℝ (fun u : C2 →L[ℝ] ℝ => al1C u) := by
    let e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)
    exact e.differentiable
  have h1 : ∀ {f : X → C2 →L[ℝ] ℝ}, DifferentiableAt ℝ f x → DifferentiableAt ℝ (fun w => al1C (f w)) x :=
    fun hf => (hc _).comp x hf
  have := DifferentiableAt.pairedWedge (μ := fun _ : X => ContinuousLinearMap.mul ℝ ℝ) (differentiableAt_const _) (h1 hf) (h1 hg)
  simpa only [wC, ContinuousAlternatingMap.wedge_def] using this

/-- the `C2`-level primitive `β_j` -/
noncomputable def b2 (j : Fin 3) (y : C2) : C2 [⋀^Fin 2]→L[ℝ] ℝ :=
  (1 / 3 : ℝ) • (wC (xiL j y) (iwL (j + 2) (j + 1) y) + wC (xiL (j + 1) y) (iwL (j + 2) j y) -
    wC (xiL (j + 2) y) (iwL j (j + 1) y + iwL (j + 1) j y))

noncomputable def bt (y : C2) : C2 [⋀^Fin 2]→L[ℝ] ℝ := (-4 : ℝ) • ((2 : ℝ) • b2 0 y + b2 1 y)

theorem differentiableAt_b2 (j : Fin 3) (z : C2) (hz : 2 < sqNorm z) : DifferentiableAt ℝ (fun y => b2 j y) z := by
  have hx : ∀ k, DifferentiableAt ℝ (fun y => xiL k y) z := fun k => hd_xiL k z hz
  have hi : ∀ a b, DifferentiableAt ℝ (fun y => iwL a b y) z := fun a b => hd_iwL a b z hz
  have h1 := differentiableAt_wC (hx j) (hi (j + 2) (j + 1))
  have h2 := differentiableAt_wC (hx (j + 1)) (hi (j + 2) j)
  have h3 := differentiableAt_wC (hx (j + 2)) ((hi j (j + 1)).add (hi (j + 1) j))
  unfold b2
  exact (DifferentiableAt.const_smul (h1.add h2 |>.sub h3) (1 / 3 : ℝ))

theorem differentiableAt_bt (z : C2) (hz : 2 < sqNorm z) : DifferentiableAt ℝ bt z := by
  have h0 := differentiableAt_b2 0 z hz
  have h1 := differentiableAt_b2 1 z hz
  unfold bt
  exact (DifferentiableAt.const_smul (((h0.const_smul (2 : ℝ)).add h1)) (-4 : ℝ))

theorem endBeta_apply (j : Fin 3) (z : C2) (hz : 2 < sqNorm z) (p q : W) :
    endBeta j z ![p, q] = b2 j z ![p.2, q.2] := by
  unfold endBeta b2
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    w2_apply, endXiFlat_eq _ z hz, endIW_eq, sndForm_apply, wC_apply, ContinuousLinearMap.add_apply, smul_eq_mul]

theorem endBetaPsi_eq (z : C2) (hz : 2 < sqNorm z) :
    endBetaPsi z = (bt z).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2) := by
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  unfold endBetaPsi bt
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, endBeta_apply _ z hz,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
  have e : (Prod.snd ∘ ![v 0, v 1] : Fin 2 → C2) = ![(v 0).2, (v 1).2] := by
    funext i; fin_cases i <;> rfl
  simp [e]


theorem extDeriv_endBetaPsi (n : E3) (z : C2) (hz : 2 < sqNorm z) :
    extDeriv (fun q : W => endBetaPsi q.2) (n, z) =
      (extDeriv bt z).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2) := by
  have hopen : IsOpen {q : W | 2 < sqNorm q.2} :=
    isOpen_lt continuous_const (by
      have : Continuous (fun y : C2 => sqNorm y) := hd_sq.continuous
      exact this.comp continuous_snd)
  have hev : (fun q : W => endBetaPsi q.2) =ᶠ[nhds (n, z)]
      fun q : W => (bt (Prod.snd q)).compContinuousLinearMap (fderiv ℝ Prod.snd q) := by
    filter_upwards [hopen.mem_nhds (show (n, z) ∈ {q : W | 2 < sqNorm q.2} from hz)] with q hq
    rw [endBetaPsi_eq q.2 hq]
    congr 1
    exact (ContinuousLinearMap.fderiv (ContinuousLinearMap.snd ℝ E3 C2)).symm
  have h := extDeriv_pullback (𝕜 := ℝ) (f := (Prod.snd : W → C2)) (x := (n, z)) (r := 2)
    (differentiableAt_bt z hz) (contDiff_snd.contDiffAt) (by simp)
  unfold extDeriv
  rw [hev.fderiv_eq]
  have h' := h
  unfold extDeriv at h'
  rw [h']
  congr 1
  exact (ContinuousLinearMap.fderiv (ContinuousLinearMap.snd ℝ E3 C2))

theorem sndForm_eq (f : C2 →L[ℝ] ℝ) :
    sndForm f = (al1C f).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2) := by
  ext v; simp [sndForm, al1C]

theorem w2_sndForm (f g : C2 →L[ℝ] ℝ) :
    w2 (sndForm f) (sndForm g) = (wC f g).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2) := by
  rw [sndForm_eq, sndForm_eq, w2, wC, ContinuousAlternatingMap.wedge_compContinuousLinearMap]

theorem thetaCLM_eq (z : C2) : thetaCLM z = thL z := by
  apply ContinuousLinearMap.ext; intro v; rw [thetaCLM_apply, thL_apply]

theorem dx_eq (j : Fin 3) (z : C2) : dx j z = dxL j z := by
  apply ContinuousLinearMap.ext; intro v; rw [dxL_apply]

noncomputable def W2 (j : Fin 3) (z : C2) : C2 [⋀^Fin 2]→L[ℝ] ℝ :=
  wC (thL z) (dxL j z) - Vfun z • wC (dxL (j + 1) z) (dxL (j + 2) z)

theorem endWTN_eq (j : Fin 3) (z : C2) :
    endWTN j z = (W2 j z).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2) := by
  unfold endWTN W2 endTheta
  rw [thetaCLM_eq, dx_eq, dx_eq, dx_eq, w2_sndForm, w2_sndForm]
  ext v
  simp [endV]

noncomputable def aC (j : Fin 3) (z : C2) : C2 [⋀^Fin 3]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 2) (al1C (xiL j z)) (W2 j z)

theorem wedge_xi_W (j : Fin 3) (z : C2) (hz : 2 < sqNorm z) :
    ContinuousAlternatingMap.wedge (k := 1) (l := 2) (endXiFlat j z) (endWTN j z) =
      (aC j z).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2) := by
  rw [endXiFlat_eq j z hz, endWTN_eq, sndForm_eq, aC, ContinuousAlternatingMap.wedge_compContinuousLinearMap]

noncomputable def psiL2 (z : C2) : C2 [⋀^Fin 3]→L[ℝ] ℝ := -aC 0 z
noncomputable def psiP2 (z : C2) : C2 [⋀^Fin 3]→L[ℝ] ℝ := -(9 • aC 0 z - 4 • aC 1 z - 4 • aC 2 z)

theorem endPsiL_eq (z : C2) (hz : 2 < sqNorm z) :
    endPsiL z = (psiL2 z).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2) := by
  unfold endPsiL psiL2
  rw [wedge_xi_W 0 z hz]
  ext v; simp

theorem endPsiP_eq (z : C2) (hz : 2 < sqNorm z) :
    endPsiP z = (psiP2 z).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2) := by
  unfold endPsiP psiP2
  rw [wedge_xi_W 0 z hz, wedge_xi_W 1 z hz, wedge_xi_W 2 z hz]
  ext v; simp

theorem alt3_six {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (η : E [⋀^Fin 3]→L[ℝ] ℝ) (x y z : E) :
    η ![y, x, z] = -η ![x, y, z] ∧ η ![x, z, y] = -η ![x, y, z] ∧ η ![y, z, x] = η ![x, y, z] ∧
    η ![z, x, y] = η ![x, y, z] ∧ η ![z, y, x] = -η ![x, y, z] := by
  have s01 : ∀ a b c : E, η ![b, a, c] = -η ![a, b, c] := by
    intro a b c
    have h := η.toAlternatingMap.map_swap ![a, b, c] (i := 0) (j := 1) (by decide)
    have e : (![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1) = ![b, a, c] := by
      funext i; fin_cases i <;> rfl
    rw [e] at h
    exact h
  have s12 : ∀ a b c : E, η ![a, c, b] = -η ![a, b, c] := by
    intro a b c
    have h := η.toAlternatingMap.map_swap ![a, b, c] (i := 1) (j := 2) (by decide)
    have e : (![a, b, c] ∘ Equiv.swap (1 : Fin 3) 2) = ![a, c, b] := by
      funext i; fin_cases i <;> rfl
    rw [e] at h
    exact h
  have e1 := s12 y x z
  have e2 := s01 x y z
  have e3 := s01 x z y
  have e4 := s12 x y z
  have e5 := s01 y z x
  refine ⟨s01 x y z, s12 x y z, ?_, ?_, ?_⟩ <;> linarith

theorem alt3_zero_of_sorted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (η : E [⋀^Fin 3]→L[ℝ] ℝ)
    (f : Fin 4 → E) (h012 : η ![f 0, f 1, f 2] = 0) (h013 : η ![f 0, f 1, f 3] = 0)
    (h023 : η ![f 0, f 2, f 3] = 0) (h123 : η ![f 1, f 2, f 3] = 0)
    (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : η ![f a, f b, f c] = 0 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := alt3_six η (f 0) (f 1) (f 2)
  obtain ⟨b1, b2, b3, b4, b5⟩ := alt3_six η (f 0) (f 1) (f 3)
  obtain ⟨c1, c2, c3, c4, c5⟩ := alt3_six η (f 0) (f 2) (f 3)
  obtain ⟨d1, d2, d3, d4, d5⟩ := alt3_six η (f 1) (f 2) (f 3)
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hac hbc ⊢ <;> linarith

theorem alt3_eq_zero (η : (ℂ × ℂ) [⋀^Fin 3]→L[ℝ] ℝ) (f : Fin 4 → ℂ × ℂ) (hf : LinearIndependent ℝ f)
    (h012 : η ![f 0, f 1, f 2] = 0) (h013 : η ![f 0, f 1, f 3] = 0)
    (h023 : η ![f 0, f 2, f 3] = 0) (h123 : η ![f 1, f 2, f 3] = 0) : η = 0 := by
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (ℂ × ℂ) := by
    rw [Module.finrank_prod, Complex.finrank_real_complex]; simp
  let b := basisOfLinearIndependentOfCardEqFinrank hf hcard
  have hb : ∀ i, b i = f i := fun i => by simp [b]
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine Module.Basis.ext_alternating b (fun v hv => ?_)
  simp only [hb]
  have hne : ∀ i j : Fin 3, i ≠ j → v i ≠ v j := fun i j h e => h (hv e)
  have e : (fun i : Fin 3 => f (v i)) = ![f (v 0), f (v 1), f (v 2)] := by
    funext i; fin_cases i <;> rfl
  show η (fun i => f (v i)) = 0
  rw [e]
  exact alt3_zero_of_sorted η f h012 h013 h023 h123 _ _ _ (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))


end ExtGammaMatch
end Approx
end EinsteinSmallDiameter
