import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd17
import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd12

/-!
# Phi1RefReadingEnd18: the readings of `μ_i` and `ξ₀^♭` on the basis of `E4`: model + error
* `Terr`, `Xerr`: the exponentially small parts (`Ejcd`, `EPcd`) of `κ⁻¹ W_k(X_m z, D ghF e_a)` and `κ⁻¹ g_Y(X₀ z, D ghF e_a)`;
* `Mu_eq`: `κ⁻¹ μ_i(D fEnd e_a) = ½ (T_{i+2,i+1} − T_{i+1,i+2})`, `Xi_eq`: `κ⁻¹ ξ₀^♭(D fEnd e_a) = Xmain + Xerr`.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

noncomputable def Terr (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (k m : Fin 3)
    (a : Fin 4) (w : E4) : ℝ :=
  ∑ c : Fin 4, ∑ d : Fin 4, ucoord c (CoreCorrectionAux.Xz m (ghF P north x₀ ψ₀ s w)) *
    Ejcd AH k c d (ghF P north x₀ ψ₀ s w) * Gca P north x₀ ψ₀ s d a w

noncomputable def Xerr (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ)
    (a : Fin 4) (w : E4) : ℝ :=
  ∑ c : Fin 4, ∑ d : Fin 4, ucoord c (CoreCorrectionAux.Xz 0 (ghF P north x₀ ψ₀ s w)) *
    EPcd AH c d (ghF P north x₀ ψ₀ s w) * Gca P north x₀ ψ₀ s d a w

theorem T_eq (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (k m : Fin 3) (a : Fin 4) :
    (ghκ P s)⁻¹ * Wz AH k (ghF P north x₀ ψ₀ s w) (CoreCorrectionAux.Xz m (ghF P north x₀ ψ₀ s w))
        (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4 a)) =
      Tmain P north x₀ ψ₀ s k m a w + Terr P AH north x₀ ψ₀ s k m a w := by
  rw [Wz_split, mul_add, Tmain_eq P AH north x₀ ψ₀ s hi h hw]
  congr 1
  unfold Terr Gca
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

theorem X_eq (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (a : Fin 4) :
    (ghκ P s)⁻¹ * @inner ℝ (TangentSpace 𝓘(ℝ, E4) (AH.endMap (ghF P north x₀ ψ₀ s w))) _
        (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap (ghF P north x₀ ψ₀ s w)
          (CoreCorrectionAux.Xz 0 (ghF P north x₀ ψ₀ s w)))
        (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap (ghF P north x₀ ψ₀ s w)
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4 a))) =
      Xmain P north x₀ ψ₀ s a w + Xerr P AH north x₀ ψ₀ s a w := by
  rw [Pz_split, mul_add, Xmain_eq P AH north x₀ ψ₀ s hi h hw]
  congr 1
  unfold Xerr Gca
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

theorem aForm_Wz (AH : AtiyahHitchinData) (j k : Fin 3) (z v : C2) (hz : AH.R₁ < sqNorm z) :
    (CoreCorrectionAux.aForm AH j k).val (AH.endMap z) ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v] =
      Wz AH k z (CoreCorrectionAux.Xz j z) v := by
  show (TauCeti.RoughForm.interior (AHEndFacts.xi AH j) (AH.W k).val) (AH.endMap z) _ = _
  rw [TauCeti.RoughForm.interior_apply, CoreCorrectionAux.xi_endMap AH j z hz]
  rfl

theorem muForm_Wz (AH : AtiyahHitchinData) (i : Fin 3) (z v : C2) (hz : AH.R₁ < sqNorm z) :
    (CoreCorrectionAux.muForm AH i).val (AH.endMap z) ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v] =
      (1 / 2 : ℝ) * (Wz AH (i + 2) z (CoreCorrectionAux.Xz (i + 1) z) v -
        Wz AH (i + 1) z (CoreCorrectionAux.Xz (i + 2) z) v) := by
  rw [← aForm_Wz AH (i + 1) (i + 2) z v hz, ← aForm_Wz AH (i + 2) (i + 1) z v hz]
  rfl

theorem xiFlat_inner (AH : AtiyahHitchinData) (z v : C2) (hz : AH.R₁ < sqNorm z) :
    (PsiParts.xiFlat AH) (AH.endMap z) ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v] =
      @inner ℝ (TangentSpace 𝓘(ℝ, E4) (AH.endMap z)) _
        (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (CoreCorrectionAux.Xz 0 z)) (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v) := by
  show @inner ℝ (TangentSpace 𝓘₄ (AH.endMap z)) _ (AHEndFacts.xi AH 0 (AH.endMap z))
    (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v) = _
  rw [CoreCorrectionAux.xi_endMap AH 0 z hz]

/-- `κ⁻¹ μ_i(D fEnd e_a)` in terms of `Tmain + Terr`. -/
theorem Mu_eq (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (i : Fin 3) (a : Fin 4) :
    (ghκ P s)⁻¹ * (CoreCorrectionAux.muForm AH i).val (fEnd P AH north x₀ ψ₀ s w)
        ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) w (e4 a)] =
      (1 / 2 : ℝ) * ((Tmain P north x₀ ψ₀ s (i + 2) (i + 1) a w + Terr P AH north x₀ ψ₀ s (i + 2) (i + 1) a w) -
        (Tmain P north x₀ ψ₀ s (i + 1) (i + 2) a w + Terr P AH north x₀ ψ₀ s (i + 1) (i + 2) a w)) := by
  have hR := AH.two_lt_R₁
  have hr := h.2.1
  have hR1 : AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s w) := by
    have := (ghF_sqNorm_bounds P AH north x₀ ψ₀ s hi h hw.le).1; linarith
  rw [fEnd_mfderiv_w P AH north x₀ ψ₀ s hi h hw]
  show (ghκ P s)⁻¹ * (CoreCorrectionAux.muForm AH i).val (AH.endMap (ghF P north x₀ ψ₀ s w))
    ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4 a))] = _
  rw [muForm_Wz AH i _ _ hR1, ← T_eq P AH north x₀ ψ₀ s hi h hw (i + 2) (i + 1) a,
    ← T_eq P AH north x₀ ψ₀ s hi h hw (i + 1) (i + 2) a]
  ring

theorem Xi_eq (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (a : Fin 4) :
    (ghκ P s)⁻¹ * (PsiParts.xiFlat AH) (fEnd P AH north x₀ ψ₀ s w)
        ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) w (e4 a)] =
      Xmain P north x₀ ψ₀ s a w + Xerr P AH north x₀ ψ₀ s a w := by
  have hR := AH.two_lt_R₁
  have hr := h.2.1
  have hR1 : AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s w) := by
    have := (ghF_sqNorm_bounds P AH north x₀ ψ₀ s hi h hw.le).1; linarith
  rw [fEnd_mfderiv_w P AH north x₀ ψ₀ s hi h hw]
  show (ghκ P s)⁻¹ * (PsiParts.xiFlat AH) (AH.endMap (ghF P north x₀ ψ₀ s w))
    ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4 a))] = _
  rw [xiFlat_inner AH _ _ hR1, X_eq P AH north x₀ ψ₀ s hi h hw a]

end Phi1RR2
end Approx
end EinsteinSmallDiameter
