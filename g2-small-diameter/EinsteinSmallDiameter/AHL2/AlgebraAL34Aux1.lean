import EinsteinSmallDiameter.AHL2.GroupLeaves

/-!
# Lemmas AL3 and AL4: volume form and Hodge star under a pointwise isometry

If the differential `D = df_y : T_y Y → T_{f y} Y` preserves inner products, it is a linear isometric
equivalence (equal finite dimension). The transported orientation `D_* o_y` is `± o_{f y}`, so
`(f^* vol)_y = ± vol_y` (`Orientation.volumeForm_map`): lemma AL3. If `(f^* vol)_y = vol_y`, the sign is
`+` (the volume form vanishes nowhere), and Tau Ceti's `Orientation.formHodgeStar_compContinuousLinearMap`
gives `(f^* ⋆β)_y = ⋆(f^* β)_y`: lemma AL4.
-/

open scoped ContDiff Manifold
open Bundle Module

namespace EinsteinSmallDiameter.AHL2.AlgebraAL34Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {G : AtiyahHitchinGeometry}

/-- The differential `df_y`, assumed inner-product preserving, as a linear isometric equivalence
`T_y Y ≃ T_{f y} Y`. -/
noncomputable def dEquiv (o : TauCeti.Manifold.Orientation 𝓘₄ G.Y (Fin 4)) (f : G.Y → G.Y)
    (y : G.Y) (hinner : ∀ v w : TangentSpace 𝓘₄ y,
      @inner ℝ (TangentSpace 𝓘₄ (f y)) _ (mfderiv 𝓘₄ 𝓘₄ f y v) (mfderiv 𝓘₄ 𝓘₄ f y w) =
        @inner ℝ (TangentSpace 𝓘₄ y) _ v w) :
    TangentSpace 𝓘₄ y ≃ₗᵢ[ℝ] TangentSpace 𝓘₄ (f y) :=
  letI := o.fact_finrank_tangentSpace y
  letI : FiniteDimensional ℝ (TangentSpace 𝓘₄ y) :=
    Module.finite_of_finrank_pos (by rw [(o.fact_finrank_tangentSpace y).out]; norm_num)
  (LinearMap.isometryOfInner (mfderiv 𝓘₄ 𝓘₄ f y).toLinearMap hinner).toLinearIsometryEquiv
    ((o.fact_finrank_tangentSpace y).out.trans (o.fact_finrank_tangentSpace (f y)).out.symm)

theorem dEquiv_apply (o : TauCeti.Manifold.Orientation 𝓘₄ G.Y (Fin 4)) (f : G.Y → G.Y)
    (y : G.Y) (hinner : ∀ v w : TangentSpace 𝓘₄ y,
      @inner ℝ (TangentSpace 𝓘₄ (f y)) _ (mfderiv 𝓘₄ 𝓘₄ f y v) (mfderiv 𝓘₄ 𝓘₄ f y w) =
        @inner ℝ (TangentSpace 𝓘₄ y) _ v w) (v : TangentSpace 𝓘₄ y) :
    dEquiv o f y hinner v = mfderiv 𝓘₄ 𝓘₄ f y v := rfl

/-- The transported orientation `D_* o_y` is `o_{f y}` or `−o_{f y}`. -/
theorem map_eq_or (o : TauCeti.Manifold.Orientation 𝓘₄ G.Y (Fin 4)) (f : G.Y → G.Y)
    (y : G.Y) (hinner : ∀ v w : TangentSpace 𝓘₄ y,
      @inner ℝ (TangentSpace 𝓘₄ (f y)) _ (mfderiv 𝓘₄ 𝓘₄ f y v) (mfderiv 𝓘₄ 𝓘₄ f y w) =
        @inner ℝ (TangentSpace 𝓘₄ y) _ v w) :
    Orientation.map (Fin 4) (dEquiv o f y hinner).toLinearEquiv (o.orientationAt y) =
        o.orientationAt (f y) ∨
      Orientation.map (Fin 4) (dEquiv o f y hinner).toLinearEquiv (o.orientationAt y) =
        -o.orientationAt (f y) := by
  letI : FiniteDimensional ℝ (TangentSpace 𝓘₄ (f y)) :=
    Module.finite_of_finrank_pos (by rw [(o.fact_finrank_tangentSpace (f y)).out]; norm_num)
  exact Orientation.eq_or_eq_neg _ _ (by rw [(o.fact_finrank_tangentSpace (f y)).out]; simp)

/-- If `D_* o_y = o_{f y}`, then `(f^* vol)_y = vol_y`. -/
theorem pullback_vol_of_map_eq (o : TauCeti.Manifold.Orientation 𝓘₄ G.Y (Fin 4)) (f : G.Y → G.Y)
    (y : G.Y) (hinner : ∀ v w : TangentSpace 𝓘₄ y,
      @inner ℝ (TangentSpace 𝓘₄ (f y)) _ (mfderiv 𝓘₄ 𝓘₄ f y v) (mfderiv 𝓘₄ 𝓘₄ f y w) =
        @inner ℝ (TangentSpace 𝓘₄ y) _ v w)
    (h : Orientation.map (Fin 4) (dEquiv o f y hinner).toLinearEquiv (o.orientationAt y) =
        o.orientationAt (f y)) :
    TauCeti.mpullback 𝓘₄ 𝓘₄ f (TauCeti.riemannianVolumeForm o) y =
      TauCeti.riemannianVolumeForm o y := by
  letI := o.fact_finrank_tangentSpace y
  letI := o.fact_finrank_tangentSpace (f y)
  ext v
  rw [TauCeti.mpullback_apply, TauCeti.riemannianVolumeForm_apply,
    TauCeti.riemannianVolumeForm_apply]
  have hD : (fun i ↦ mfderiv 𝓘₄ 𝓘₄ f y (v i)) = (dEquiv o f y hinner) ∘ v := rfl
  have hv : v = (dEquiv o f y hinner).symm ∘ ((dEquiv o f y hinner) ∘ v) := by
    funext i; simp
  rw [hD, ← h, Orientation.volumeForm_map, ← hv]

/-- If `D_* o_y = −o_{f y}`, then `(f^* vol)_y = −vol_y`. -/
theorem pullback_vol_of_map_eq_neg (o : TauCeti.Manifold.Orientation 𝓘₄ G.Y (Fin 4)) (f : G.Y → G.Y)
    (y : G.Y) (hinner : ∀ v w : TangentSpace 𝓘₄ y,
      @inner ℝ (TangentSpace 𝓘₄ (f y)) _ (mfderiv 𝓘₄ 𝓘₄ f y v) (mfderiv 𝓘₄ 𝓘₄ f y w) =
        @inner ℝ (TangentSpace 𝓘₄ y) _ v w)
    (h : Orientation.map (Fin 4) (dEquiv o f y hinner).toLinearEquiv (o.orientationAt y) =
        -o.orientationAt (f y)) :
    TauCeti.mpullback 𝓘₄ 𝓘₄ f (TauCeti.riemannianVolumeForm o) y =
      -TauCeti.riemannianVolumeForm o y := by
  letI := o.fact_finrank_tangentSpace y
  letI := o.fact_finrank_tangentSpace (f y)
  ext v
  rw [TauCeti.mpullback_apply, ContinuousAlternatingMap.neg_apply,
    TauCeti.riemannianVolumeForm_apply, TauCeti.riemannianVolumeForm_apply]
  have hD : (fun i ↦ mfderiv 𝓘₄ 𝓘₄ f y (v i)) = (dEquiv o f y hinner) ∘ v := rfl
  have hv : v = (dEquiv o f y hinner).symm ∘ ((dEquiv o f y hinner) ∘ v) := by
    funext i; simp
  have h' := congrArg Orientation.volumeForm h
  rw [Orientation.volumeForm_neg_orientation] at h'
  have h'' := congrArg (fun φ => φ ((dEquiv o f y hinner) ∘ v)) h'
  simp only [AlternatingMap.neg_apply] at h''
  rw [Orientation.volumeForm_map, ← hv] at h''
  rw [hD, h'', neg_neg]

/-- **Lemma AL3** (`AlgebraLeaves.mpullback_vol_eq_or`). -/
theorem mpullback_vol_eq_or' (o : TauCeti.Manifold.Orientation 𝓘₄ G.Y (Fin 4)) (f : G.Y → G.Y)
    (y : G.Y) (hinner : ∀ v w : TangentSpace 𝓘₄ y,
      @inner ℝ (TangentSpace 𝓘₄ (f y)) _ (mfderiv 𝓘₄ 𝓘₄ f y v) (mfderiv 𝓘₄ 𝓘₄ f y w) =
        @inner ℝ (TangentSpace 𝓘₄ y) _ v w) :
    TauCeti.mpullback 𝓘₄ 𝓘₄ f (TauCeti.riemannianVolumeForm o) y = TauCeti.riemannianVolumeForm o y ∨
      TauCeti.mpullback 𝓘₄ 𝓘₄ f (TauCeti.riemannianVolumeForm o) y =
        -TauCeti.riemannianVolumeForm o y := by
  rcases map_eq_or o f y hinner with h | h
  · exact Or.inl (pullback_vol_of_map_eq o f y hinner h)
  · exact Or.inr (pullback_vol_of_map_eq_neg o f y hinner h)

/-- If `(f^* vol)_y = vol_y`, the differential carries the orientation at `y` to that at `f y`. -/
theorem map_eq_of_vol (o : TauCeti.Manifold.Orientation 𝓘₄ G.Y (Fin 4)) (f : G.Y → G.Y)
    (y : G.Y) (hinner : ∀ v w : TangentSpace 𝓘₄ y,
      @inner ℝ (TangentSpace 𝓘₄ (f y)) _ (mfderiv 𝓘₄ 𝓘₄ f y v) (mfderiv 𝓘₄ 𝓘₄ f y w) =
        @inner ℝ (TangentSpace 𝓘₄ y) _ v w)
    (hvol : TauCeti.mpullback 𝓘₄ 𝓘₄ f (TauCeti.riemannianVolumeForm o) y =
      TauCeti.riemannianVolumeForm o y) :
    Orientation.map (Fin 4) (dEquiv o f y hinner).toLinearEquiv (o.orientationAt y) =
      o.orientationAt (f y) := by
  rcases map_eq_or o f y hinner with h | h
  · exact h
  · exfalso
    have h2 := pullback_vol_of_map_eq_neg o f y hinner h
    rw [hvol] at h2
    have h3 : TauCeti.riemannianVolumeForm o y + TauCeti.riemannianVolumeForm o y = 0 := by
      nth_rewrite 1 [h2]; exact neg_add_cancel _
    have h4 : (2 : ℝ) • TauCeti.riemannianVolumeForm o y = 0 := by rw [two_smul]; exact h3
    exact TauCeti.riemannianVolumeForm_apply_ne_zero o y
      ((smul_eq_zero.mp h4).resolve_left two_ne_zero)

/-- **Lemma AL4** (`AlgebraLeaves.mpullback_hodgeStar_apply`). -/
theorem mpullback_hodgeStar_apply' (o : TauCeti.Manifold.Orientation 𝓘₄ G.Y (Fin 4))
    (f : G.Y → G.Y) (y : G.Y) (hinner : ∀ v w : TangentSpace 𝓘₄ y,
      @inner ℝ (TangentSpace 𝓘₄ (f y)) _ (mfderiv 𝓘₄ 𝓘₄ f y v) (mfderiv 𝓘₄ 𝓘₄ f y w) =
        @inner ℝ (TangentSpace 𝓘₄ y) _ v w)
    (hvol : TauCeti.mpullback 𝓘₄ 𝓘₄ f (TauCeti.riemannianVolumeForm o) y =
      TauCeti.riemannianVolumeForm o y)
    (β : TauCeti.RoughForm 𝓘₄ G.Y ℝ 2) :
    TauCeti.mpullback 𝓘₄ 𝓘₄ f (TauCeti.RoughForm.hodgeStar o (show 2 + 2 = 4 from rfl) β) y =
      TauCeti.RoughForm.hodgeStar o (show 2 + 2 = 4 from rfl) (TauCeti.mpullback 𝓘₄ 𝓘₄ f β) y := by
  letI := o.fact_finrank_tangentSpace y
  letI := o.fact_finrank_tangentSpace (f y)
  set D := dEquiv o f y hinner with hDdef
  have hmap := map_eq_of_vol o f y hinner hvol
  have key := Orientation.formHodgeStar_compContinuousLinearMap (o := o.orientationAt y) D
    (k := 2) (l := 2) ((o.fact_finrank_tangentSpace y).out.symm)
    ((o.fact_finrank_tangentSpace (f y)).out.symm) (β (f y))
  rw [hmap] at key
  ext v
  have hL := congrArg (fun φ => φ v) key
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hL
  have hpb : TauCeti.mpullback 𝓘₄ 𝓘₄ f β y =
      (β (f y)).compContinuousLinearMap D.toLinearIsometry.toContinuousLinearMap := by
    ext w
    rw [TauCeti.mpullback_apply]
    rfl
  rw [TauCeti.mpullback_apply, TauCeti.RoughForm.hodgeStar_apply, TauCeti.RoughForm.hodgeStar_apply,
    hpb]
  exact hL

end EinsteinSmallDiameter.AHL2.AlgebraAL34Aux1
