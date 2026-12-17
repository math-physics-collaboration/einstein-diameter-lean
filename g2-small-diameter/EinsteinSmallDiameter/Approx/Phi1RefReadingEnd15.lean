import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd13
import EinsteinSmallDiameter.Approx.Phi1BoundsMu

/-!
# Phi1RefReadingEnd15: the Killing-field contractions in the coordinates `z`
`φ₁` is built from `ι_{ξ_m} W_k` (`μ_i`) and `ξ₀^♭ = g(ξ₀, ·)` (`Ψ`), with `ξ_m(endMap z) = d endMap (X_m z)`:
* exact identities `dx_k(X_m z) = (E_m x)_k`, `θ(X_m z) = 2 x_m/|x|` (`dx_Xz`, `theta_Xz`);
* vector level: `Wz_split`, `Pz_split`: `W_k(d endMap u, d endMap v) = W_k^TN(u,v) + ∑_{cd} u_c v_d E_{kcd}` and the same for `g_Y`
  against `g_TN` (the error entries `E^P_{cd} = P_{cd} − GTN_{cd}`).
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- the rotation field `x ↦ (E_m x)` evaluated on coordinates: `(E_m x)_k`. -/
noncomputable def rotc (m k : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  ![![0, x 2, -(x 1)], ![-(x 2), 0, x 0], ![x 1, -(x 0), 0]] m k

theorem dx_Xz (m k : Fin 3) (z : C2) : dx k z (CoreCorrectionAux.Xz m z) = rotc m k (xh z) := by
  fin_cases m <;> fin_cases k <;>
    simp [dx_zero, dx_one, dx_two, CoreCorrectionAux.Xz, rotc, xh, Complex.mul_re, Complex.mul_im,
      Complex.normSq_apply] <;> ring

theorem theta_Xz (m : Fin 3) (z : C2) (hz : 0 < sqNorm z) :
    theta z (CoreCorrectionAux.Xz m z) = 2 * xh z m / sqNorm z := by
  have hnum : 4 * (conj z.1 * (CoreCorrectionAux.Xz m z).1 + conj z.2 * (CoreCorrectionAux.Xz m z).2).im =
      2 * xh z m := by
    fin_cases m <;>
      simp [CoreCorrectionAux.Xz, xh, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring
  unfold theta
  rw [hnum]

theorem endMap_inner (AH : AtiyahHitchinData) (z u v : C2) :
    @inner ℝ (TangentSpace 𝓘(ℝ, E4) (AH.endMap z)) _ (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z u)
        (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v) =
      ∑ c : Fin 4, ∑ d : Fin 4, ucoord c u * ucoord d v * pullMetric AH.endMap z c d := by
  set M := fun b : Fin 4 ↦ mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis b) with hM
  have h1 : ∀ e, mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z e = ∑ b : Fin 4, ucoord b e • M b := fun e ↦
    clm_expand' (F' := TangentSpace 𝓘₄ (AH.endMap z)) (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z) e
  rw [h1 u, h1 v, sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  simp only [pullMetric, hM]
  ring

/-- the vector-level form of `W_k` read through `d endMap`. -/
noncomputable def Wz (AH : AtiyahHitchinData) (k : Fin 3) (z u v : C2) : ℝ :=
  (AH.W k).val (AH.endMap z) ![mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z u, mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v]

theorem Wz_split (AH : AtiyahHitchinData) (k : Fin 3) (z u v : C2) :
    Wz AH k z u v = WTN k z u v + ∑ c : Fin 4, ∑ d : Fin 4, ucoord c u * ucoord d v * Ejcd AH k c d z := by
  unfold Wz
  rw [Wz_expand AH k z u v, WTN_expand, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  unfold Ejcd; ring

/-- the error entries of the metric. -/
noncomputable def EPcd (AH : AtiyahHitchinData) (c d : Fin 4) (z : C2) : ℝ :=
  pullMetric AH.endMap z c d - GTN z c d

theorem gTN_expand (z u v : C2) :
    gTN z u v = ∑ c : Fin 4, ∑ d : Fin 4, ucoord c u * ucoord d v * GTN z c d := by
  unfold GTN gTN
  simp only [Fin.sum_univ_three]
  rw [theta_expand z u, theta_expand z v, dx_expand 0 z u, dx_expand 1 z u, dx_expand 2 z u, dx_expand 0 z v,
    dx_expand 1 z v, dx_expand 2 z v]
  simp only [Fin.sum_univ_four]
  ring

theorem Pz_split (AH : AtiyahHitchinData) (z u v : C2) :
    @inner ℝ (TangentSpace 𝓘(ℝ, E4) (AH.endMap z)) _ (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z u)
        (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v) =
      gTN z u v + ∑ c : Fin 4, ∑ d : Fin 4, ucoord c u * ucoord d v * EPcd AH c d z := by
  rw [endMap_inner AH z u v, gTN_expand, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  unfold EPcd; ring

theorem EPcd_smooth (AH : AtiyahHitchinData) (c d : Fin 4) :
    ContDiffOn ℝ 3 (EPcd AH c d) {z | AH.R₁ < sqNorm z} := by
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  have h1 := (pullMetric_smooth_aux AH c d).of_le h3
  have hR := AH.two_lt_R₁
  have h2 : ContDiffOn ℝ 3 (fun z ↦ GTN z c d) {z | AH.R₁ < sqNorm z} := fun z hz ↦
    ((GTN_contDiffAt z (by have : AH.R₁ < sqNorm z := hz; linarith) c d).of_le h3).contDiffWithinAt
  exact h1.sub h2

theorem EPcd_exp (AH : AtiyahHitchinData) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (c d : Fin 4), ∀ k ≤ 3, ∀ z : C2,
    AH.R₁ < sqNorm z → ‖iteratedFDeriv ℝ k (EPcd AH c d) z‖ ≤ B * Real.exp (-AH.c * sqNorm z) := by
  refine ⟨∑ k ∈ Finset.range 4, max (AH.C k) 0, Finset.sum_nonneg fun k _ ↦ le_max_right _ _,
    fun c d k hk z hz ↦ ?_⟩
  have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
  set Ef : C2 → Fin 4 → Fin 4 → ℝ := fun z ↦ pullMetric AH.endMap z - fun a b ↦ gTN z (basis a) (basis b)
    with hEf
  have hEfd : ContDiffAt ℝ 3 Ef z := by
    have hmem : z ∈ {z : C2 | AH.R₁ < sqNorm z} := hz
    refine contDiffAt_pi.2 fun a ↦ contDiffAt_pi.2 fun b ↦ ?_
    exact (EPcd_smooth AH a b).contDiffAt (hopen.mem_nhds hmem)
  set L : (Fin 4 → Fin 4 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj d : (Fin 4 → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj c) with hL
  have hLEf : EPcd AH c d = L ∘ Ef := by
    funext z'; simp [EPcd, hL, hEf, GTN]
  have hLn : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    simp only [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, one_mul]
    exact (norm_le_pi_norm (f c) d).trans (norm_le_pi_norm f c)
  rw [hLEf]
  have h1 := L.norm_iteratedFDeriv_comp_left hEfd (n := k) (by exact_mod_cast hk)
  have h2 := AH.metric_close k z hz
  refine h1.trans ?_
  calc ‖L‖ * ‖iteratedFDeriv ℝ k Ef z‖ ≤ 1 * (AH.C k * Real.exp (-AH.c * sqNorm z)) := by
        apply mul_le_mul hLn h2 (norm_nonneg _) zero_le_one
    _ ≤ (∑ k ∈ Finset.range 4, max (AH.C k) 0) * Real.exp (-AH.c * sqNorm z) := by
        rw [one_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have hk4 : k ∈ Finset.range 4 := by simp; omega
        calc AH.C k ≤ max (AH.C k) 0 := le_max_left _ _
          _ ≤ _ := Finset.single_le_sum (f := fun k ↦ max (AH.C k) 0) (fun k _ ↦ le_max_right _ _) hk4

end Phi1RR2
end Approx
end EinsteinSmallDiameter
