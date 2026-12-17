import EinsteinSmallDiameter.AHL2.CutoffLeaves

/-!
# Proofs of the lemmas AN2, AN3, AN4 of `AHL2/AnalysisLeaves.lean`

* AN2 `flow_vol_eventually'`: small rotations preserve the volume form at a point (continuity at `0`
  from AN1, values `± vol_y` from AL3).
* AN3 `lie_hodgeStar'`: `L_{ξ_j} ⋆β = ⋆ L_{ξ_j} β` pointwise (AL4 for small `s`, differentiate with AN1).
* AN4 `codiff_lieForm'`: `d*β = 0 ⇒ d*(L_{ξ_j} β) = 0`.
The earlier lemmas AN1 (and AN2, AN3) of the same file enter as hypotheses.
-/

open scoped ContDiff Manifold Topology
open Bundle

namespace EinsteinSmallDiameter.AHL2.AnalysisAN234Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (G : AtiyahHitchinGeometry)

/-- The differential of a rotation preserves inner products (Myers–Steenrod, `rot_isometry`). -/
theorem flow_inner (j : Fin 3) (s : ℝ) (y : G.Y) (v w : TangentSpace 𝓘₄ y) :
    @inner ℝ (TangentSpace 𝓘₄ (flow G j s y)) _ (mfderiv 𝓘₄ 𝓘₄ (flow G j s) y v)
      (mfderiv 𝓘₄ 𝓘₄ (flow G j s) y w) = @inner ℝ (TangentSpace 𝓘₄ y) _ v w :=
  Isometry.inner_mfderiv (I := 𝓘₄) (J := 𝓘₄) (G.rot_isometry _) y v w

theorem flow_zero (j : Fin 3) : flow G j 0 = id := by
  funext y
  simp [flow, AHXiAux2.rotSO3_zero, G.rot_one]

/-- A function with values in `{v, −v}`, `v ≠ 0`, continuous at `0` with value `v`, is `v` near `0`. -/
theorem eventually_eq_of_pm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F} {v : F}
    (hc : ContinuousAt g 0) (h0 : g 0 = v) (hv : v ≠ 0) (hpm : ∀ s, g s = v ∨ g s = -v) :
    ∀ᶠ s in 𝓝 (0 : ℝ), g s = v := by
  have hc' : Filter.Tendsto g (𝓝 0) (𝓝 v) := h0 ▸ hc
  filter_upwards [hc'.eventually (Metric.ball_mem_nhds v (norm_pos_iff.2 hv))] with s hs
  rcases hpm s with h | h
  · exact h
  · exfalso
    rw [h, dist_eq_norm, show -v - v = (-2 : ℝ) • v by module, norm_smul] at hs
    norm_num at hs
    linarith [norm_nonneg v]

/-- **AN2.** -/
theorem flow_vol_eventually'
    (hpb : ∀ (j : Fin 3) {k : ℕ} (α : TauCeti.SmoothForm 𝓘₄ G.Y ℝ k) (y : G.Y),
      HasDerivAt (F := E4 [⋀^Fin k]→L[ℝ] ℝ) (fun s ↦ TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) α.val y)
        (TauCeti.mlieDerivForm (gen G j) α.val y) 0)
    (j : Fin 3) (y : G.Y) :
    ∀ᶠ s in 𝓝 (0 : ℝ), TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) (TauCeti.riemannianVolumeForm G.orientation) y =
      TauCeti.riemannianVolumeForm G.orientation y := by
  let V : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 4 :=
    ⟨TauCeti.riemannianVolumeForm G.orientation,
      (TauCeti.isSmoothForm_riemannianVolumeForm (n := ∞) G.orientation).mem_smoothBundleForms⟩
  have hc := (hpb j V y).continuousAt
  refine eventually_eq_of_pm (F := E4 [⋀^Fin 4]→L[ℝ] ℝ) hc ?_
    (TauCeti.riemannianVolumeForm_apply_ne_zero G.orientation y) ?_
  · show TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j 0) (TauCeti.riemannianVolumeForm G.orientation) y = _
    rw [flow_zero, TauCeti.mpullback_id]
  · intro s
    exact AlgebraLeaves.mpullback_vol_eq_or G.orientation (flow G j s) y (flow_inner G j s y)

/-- **AN3.** -/
theorem lie_hodgeStar'
    (hpb : ∀ (j : Fin 3) {k : ℕ} (α : TauCeti.SmoothForm 𝓘₄ G.Y ℝ k) (y : G.Y),
      HasDerivAt (F := E4 [⋀^Fin k]→L[ℝ] ℝ) (fun s ↦ TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) α.val y)
        (TauCeti.mlieDerivForm (gen G j) α.val y) 0)
    (hvol : ∀ (j : Fin 3) (y : G.Y), ∀ᶠ s in 𝓝 (0 : ℝ),
      TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) (TauCeti.riemannianVolumeForm G.orientation) y =
        TauCeti.riemannianVolumeForm G.orientation y)
    (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) (y : G.Y) :
    TauCeti.mlieDerivForm (gen G j)
        (TauCeti.RoughForm.hodgeStar G.orientation (show 2 + 2 = 4 from rfl) β.val) y =
      TauCeti.RoughForm.hodgeStar G.orientation (show 2 + 2 = 4 from rfl)
        (TauCeti.mlieDerivForm (gen G j) β.val) y := by
  have : FiniteDimensional ℝ (E4 [⋀^Fin 2]→L[ℝ] ℝ) :=
    Module.Finite.equiv (TauCeti.alternatingFormEquiv (V := E4) 2)
  let H := TauCeti.RoughForm.hodgeStar G.orientation (show 2 + 2 = 4 from rfl)
  let S : (E4 [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] (E4 [⋀^Fin 2]→L[ℝ] ℝ) :=
    { toFun := fun φ ↦ H (fun _ ↦ φ) y
      map_add' := fun φ ψ ↦ congrFun (map_add H (fun _ : G.Y ↦ φ) (fun _ ↦ ψ)) y
      map_smul' := fun c φ ↦ congrFun (map_smul H c (fun _ : G.Y ↦ φ)) y }
  have h1 := hpb j (TauCeti.SmoothForm.hodgeStar G.orientation (show 2 + 2 = 4 from rfl) β) y
  have h2 := (LinearMap.toContinuousLinearMap S).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hpb j β y)
  have heq : (fun s ↦ TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s)
      (TauCeti.SmoothForm.hodgeStar G.orientation (show 2 + 2 = 4 from rfl) β).val y) =ᶠ[𝓝 0]
      ((LinearMap.toContinuousLinearMap S) ∘
        fun s ↦ TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) β.val y) := by
    filter_upwards [hvol j y] with s hs
    exact AlgebraLeaves.mpullback_hodgeStar_apply G.orientation (flow G j s) y (flow_inner G j s y) hs
      β.val
  exact h1.unique (h2.congr_of_eventuallyEq heq)

theorem lieForm_val' (j : Fin 3) {k : ℕ} (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ k) :
    (lieForm G j β).val = TauCeti.mlieDerivForm (gen G j) β.val := by
  unfold lieForm
  rw [dif_pos (TauCeti.SmoothForm.mlieDerivForm_mem_smoothBundleForms β (GeomLeaves.gen_smooth G j))]

/-- **AN4.** -/
theorem codiff_lieForm'
    (hstar : ∀ (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) (y : G.Y),
      TauCeti.mlieDerivForm (gen G j)
          (TauCeti.RoughForm.hodgeStar G.orientation (show 2 + 2 = 4 from rfl) β.val) y =
        TauCeti.RoughForm.hodgeStar G.orientation (show 2 + 2 = 4 from rfl)
          (TauCeti.mlieDerivForm (gen G j) β.val) y)
    (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (hδ : TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) β = 0) :
    TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) (lieForm G j β) =
      0 := by
  -- `d ⋆β = 0`
  have hd : TauCeti.mextDerivₗ 𝓘₄ 2
      (TauCeti.SmoothForm.hodgeStar G.orientation (show 1 + 1 + 2 = 4 by norm_num) β) = 0 := by
    have h := TauCeti.SmoothForm.hodgeStar_codifferential G.orientation
      (show 1 + 1 + 2 = 4 by norm_num) (show 1 + (2 + 1) = 4 by norm_num) β
    rw [hδ, map_zero] at h
    norm_num at h
    exact h.symm
  -- `⋆ L β = L ⋆β`
  have hcomm : TauCeti.SmoothForm.hodgeStar G.orientation (show 1 + 1 + 2 = 4 by norm_num)
      (lieForm G j β) =
      lieForm G j (TauCeti.SmoothForm.hodgeStar G.orientation (show 1 + 1 + 2 = 4 by norm_num) β) := by
    apply Subtype.ext
    rw [TauCeti.SmoothForm.coe_hodgeStar, lieForm_val', lieForm_val', TauCeti.SmoothForm.coe_hodgeStar]
    funext y
    exact (hstar j β y).symm
  rw [TauCeti.SmoothForm.codifferential_apply G.orientation (show 1 + 1 + 2 = 4 by norm_num)
    (show 2 + 1 + 1 = 4 by norm_num), hcomm]
  have hL : TauCeti.mextDerivₗ 𝓘₄ 2
      (lieForm G j (TauCeti.SmoothForm.hodgeStar G.orientation (show 1 + 1 + 2 = 4 by norm_num) β)) =
      0 := by
    apply Subtype.ext
    rw [TauCeti.mextDerivₗ_apply, lieForm_val',
      TauCeti.SmoothForm.mextDeriv_mlieDerivForm (k := 1) _ (GeomLeaves.gen_smooth G j)]
    rw [← TauCeti.mextDerivₗ_apply, hd]
    exact TauCeti.mlieDerivForm_zero _
  rw [hL, map_zero, smul_zero]

end EinsteinSmallDiameter.AHL2.AnalysisAN234Aux1
