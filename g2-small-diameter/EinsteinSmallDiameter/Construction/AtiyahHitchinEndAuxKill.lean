import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxKillClose

/-!
# Weighted `C³` bounds for contractions with a linear field and for wedge products, in the coordinates of the end

`contrM AH A z a = ∑_b (A z)_b P_{ba}(z)` (the pull-back of `g_Y(ξ, ·)` for `ξ(endMap z) = d endMap (A z)`) and
`contrW AH A i z a` (pull-back of `W_i(ξ, ·)`) are symbols of weight `3` on `{T < |z|²}` (`symB_contrM`, `symB_contrW`), for every real-linear
`A : ℂ² → ℂ²`. `compZ` = components of a rough form of `Y` in the coordinates `z`; `symB_compZ_wedge`: weights add under `∧`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

variable (AH : AtiyahHitchinData)

/-- every vector of `ℂ²` is the combination of the real basis with its real coordinates -/
theorem vec_expand (v : C2) : v = ∑ b : Fin 4, ucoord b v • basis b := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [Fin.sum_univ_four, ucoord, basis]

/-- `ucoord b ∘ A` for a real-linear map `A`, as a continuous linear functional -/
theorem symB_ucoord_comp {T : ℝ} (hT : 1 ≤ T) (A : C2 →L[ℝ] C2) (b : Fin 4) :
    SymB 3 T 1 (fun z => ucoord b (A z)) := by
  have := SymB.clm (n := 3) hT ((ucoordCLM b).comp A)
  simpa only [ContinuousLinearMap.comp_apply, ucoordCLM_apply] using this

/-- The coefficients of `g_Y(A z, ·)` in the real coordinates: `∑_b (A z)_b P_{ba}(z)`. -/
noncomputable def contrM (A : C2 →L[ℝ] C2) (z : C2) (a : Fin 4) : ℝ :=
  ∑ b : Fin 4, ucoord b (A z) * pullMetric AH.endMap z b a

/-- The coefficients of `W_i(A z, ·)`: `∑_b (A z)_b pullW_{ba}(z)`. -/
noncomputable def contrW (A : C2 →L[ℝ] C2) (i : Fin 3) (z : C2) (a : Fin 4) : ℝ :=
  ∑ b : Fin 4, ucoord b (A z) * pullW (AH.W i) AH.endMap z b a

theorem symB_contrM {T : ℝ} (hT : 4 ≤ T) (hR : AH.R₁ ≤ T) (A : C2 →L[ℝ] C2) (a : Fin 4) :
    SymB 3 T 3 (fun z => contrM AH A z a) := by
  have hT1 : (1:ℝ) ≤ T := by linarith
  exact SymB.sum hT1 _ (fun b _ => (symB_ucoord_comp hT1 A b).mul hT1 (symB_pullMetric AH hT hR b a)
    (by norm_num))

theorem symB_contrW {T : ℝ} (hT : 4 ≤ T) (hR : AH.R₁ ≤ T) (A : C2 →L[ℝ] C2) (i : Fin 3) (a : Fin 4) :
    SymB 3 T 3 (fun z => contrW AH A i z a) := by
  have hT1 : (1:ℝ) ≤ T := by linarith
  exact SymB.sum hT1 _ (fun b _ => (symB_ucoord_comp hT1 A b).mul hT1 (symB_pullW AH hT hR i b a)
    (by norm_num))

/-- The components of a rough `k`-form of `Y` in the real coordinates `z` of the end:
`ω(d endMap e_{a₁}, …, d endMap e_{a_k})`. -/
noncomputable def compZ {k : ℕ} (om : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ k) (z : C2) (a : Fin k → Fin 4) : ℝ :=
  om (AH.endMap z) (fun i => mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis (a i)))

theorem compZ_wedge {k l : ℕ} (α : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ k)
    (β : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ l) (z : C2) (c : Fin (k + l) → Fin 4) :
    compZ AH (TauCeti.RoughForm.wedge α β) z c = (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹) *
      ∑ σ : Equiv.Perm (Fin (k + l)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (compZ AH α z (fun i => c (σ (Fin.castAdd l i))) * compZ AH β z (fun j => c (σ (Fin.natAdd k j)))) := by
  unfold compZ
  rw [TauCeti.RoughForm.wedge_apply]
  simp only [smul_eq_mul, Units.smul_def, zsmul_eq_mul]

theorem symB_compZ_wedge {T : ℝ} (hT : 1 ≤ T) {k l : ℕ} {w1 w2 : ℤ} (α : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ k)
    (β : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ l)
    (hα : ∀ a, SymB 3 T w1 (fun z => compZ AH α z a)) (hβ : ∀ b, SymB 3 T w2 (fun z => compZ AH β z b))
    (c : Fin (k + l) → Fin 4) : SymB 3 T (w1 + w2) (fun z => compZ AH (TauCeti.RoughForm.wedge α β) z c) := by
  have hs := SymB.sum hT (Finset.univ : Finset (Equiv.Perm (Fin (k + l)))) (w := w1 + w2)
    (f := fun σ z => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (compZ AH α z (fun i => c (σ (Fin.castAdd l i))) * compZ AH β z (fun j => c (σ (Fin.natAdd k j)))))
    (fun σ _ => by
      have := ((hα (fun i => c (σ (Fin.castAdd l i)))).mul hT (hβ (fun j => c (σ (Fin.natAdd k j)))) rfl).smul_const hT
        ((Equiv.Perm.sign σ : ℤ) : ℝ)
      simpa [smul_eq_mul] using this)
  have := hs.smul_const hT (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹)
  exact this.congr (fun z _ => by rw [compZ_wedge]; simp only [smul_eq_mul])

end EinsteinSmallDiameter.Construction.AHEndAux
