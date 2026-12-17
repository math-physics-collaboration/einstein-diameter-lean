import EinsteinSmallDiameter.Construction.FluxSolidAngle
import EinsteinSmallDiameter.Construction.FluxApex
import EinsteinSmallDiameter.Construction.PrequantumEngineAFlat

/-!
# Flux node, part 4: the flux through a closed PL surface

For a hit tetrahedron `[c, p, q, r]` of the cone, pull `F` back by the affine
parametrisation `tetMap : R3 → ℝ⁶` (`pullF`); the four face integrals of `F` are `bdry3 (pullF F …)`
(`bdry3_pullF`), the pulled-back form is smooth and closed off the hit parameters (`pullF_contDiffOn`, `pullF_closed`),
and at each hit `MonopoleChart` becomes a `Monopole3` of charge `sign T_F` (`pullF_monopole`). Then `bdry3_eq`
(`FluxSolidAngle`) gives `tet_flux`, and `plInt_cone_boundary` plus a regrouping of the sums gives `flux_cone'`.

Results: `tet_flux`, `flux_cone'` (the statement of `flux_cone` in `PrequantumAnalytic.lean`).
-/

open scoped ContDiff Manifold
open MeasureTheory Metric

namespace EinsteinSmallDiameter.Construction.PrequantumCert.Flux

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.PrequantumCert

/-- The linear part `z ↦ z₀(p − c) + z₁(q − c) + z₂(r − c)` of the parametrisation of `[c, p, q, r]`. -/
noncomputable def tetLin (c p q r : H) : R3 →L[ℝ] E6 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).smulRight (toE6 p - toE6 c) +
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).smulRight (toE6 q - toE6 c) +
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).smulRight (toE6 r - toE6 c)

/-- The affine parametrisation `z ↦ c + z₀(p − c) + z₁(q − c) + z₂(r − c)` of the tetrahedron, in the chart. -/
noncomputable def tetMap (c p q r : H) (z : R3) : E6 := toE6 c + tetLin c p q r z

/-- The pull-back of a 2-form on `H°` to the parameter space of `[c, p, q, r]` (junk `0` where the point is off `H°`). -/
noncomputable def pullF (G : Form2) (c p q r : H) (z : R3) : R3 [⋀^Fin 2]→L[ℝ] ℝ :=
  (engineA_flat G (tetMap c p q r z)).compContinuousLinearMap (tetLin c p q r)

/-- The sign of a hit `(F, y)` of the tetrahedron `[c, p, q, r]`, as in `ConeCount`. -/
noncomputable def sgnTF (c p q r : H) (h : Fam × H) : ℤ :=
  if 0 < TF h.1 h.2 (vsub p c) (vsub q c) (vsub r c) then 1 else -1

theorem tetMap_apply (c p q r : H) (z : R3) :
    tetMap c p q r z = toE6 c + z 0 • (toE6 p - toE6 c) + z 1 • (toE6 q - toE6 c) + z 2 • (toE6 r - toE6 c) := by
  simp [tetMap, tetLin, add_assoc]

/-! ### Lemmas -/

/-- The parametrisation in terms of `affComb3`. Proof plan: `ext i; fin_cases i`, `tetMap_apply`,
`affComb3`, `toE6`; `ring`. -/
theorem affComb3_eq_tetMap (c p q r : H) (z : R3) :
    affComb3 c p q r (z 0) (z 1) (z 2) = toE6.symm (tetMap c p q r z) := by
  apply toE6.injective
  rw [Equiv.apply_symm_apply, tetMap_apply]
  ext i
  fin_cases i <;> simp [affComb3]

/-- `tetMap` is affine. -/
theorem fc_tetMap_aff (c p q r : H) (A B C : R3) (s t : ℝ) :
    tetMap c p q r (A + s • (B - A) + t • (C - A)) =
      tetMap c p q r A + s • (tetMap c p q r B - tetMap c p q r A) +
        t • (tetMap c p q r C - tetMap c p q r A) := by
  simp only [tetMap, map_add, map_smul, map_sub]
  module

/-- `tetLin` of a difference. -/
theorem fc_tetLin_sub (c p q r : H) (A B : R3) :
    tetLin c p q r (B - A) = tetMap c p q r B - tetMap c p q r A := by
  simp [tetMap]

/-- A `tri3` of the pull-back is the `triInt` over the image triangle. -/
theorem fc_tri3_pullF (G : Form2) (c p q r : H) (A B C : R3) :
    tri3 (pullF G c p q r) A B C =
      triInt G (toE6.symm (tetMap c p q r A)) (toE6.symm (tetMap c p q r B))
        (toE6.symm (tetMap c p q r C)) := by
  unfold tri3 triInt
  refine integral_congr_ae (Filter.Eventually.of_forall fun st => ?_)
  simp only [pullF, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have e1 : (⇑(tetLin c p q r) ∘ ![B - A, C - A]) =
      ![tetMap c p q r B - tetMap c p q r A, tetMap c p q r C - tetMap c p q r A] := by
    ext i; fin_cases i <;> simp [fc_tetLin_sub]
  rw [e1, engineA_formAt_eq, engineA_toE6_affComb]
  simp only [Equiv.apply_symm_apply, fc_tetMap_aff]

/-- `tetMap` at the vertices of the standard simplex. -/
theorem fc_tetMap_vert (c p q r : H) :
    tetMap c p q r 0 = toE6 c ∧ tetMap c p q r (eR 0) = toE6 p ∧ tetMap c p q r (eR 1) = toE6 q ∧
      tetMap c p q r (eR 2) = toE6 r := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [tetMap_apply] <;> simp [eR, Pi.single_apply]

/-- **B1.** The four face integrals of `G` are `bdry3` of the pull-back (no hypothesis: `formAt`
and `engineA_flat` have the same junk values). Proof plan: unfold `bdry3`, `tri3`, `triInt`; `engineA_formAt_eq`;
the face points: `tetMap` of `eᵢ + s(eⱼ − eᵢ) + t(e_k − eᵢ)` is `toE6 (affComb …)` (`tetMap_apply`,
`engineA_toE6_affComb`), and `tetLin (eⱼ − eᵢ)` is the edge vector; `ContinuousAlternatingMap.compContinuousLinearMap_apply`. -/
theorem bdry3_pullF (G : Form2) (c p q r : H) :
    bdry3 (pullF G c p q r) = triInt G p q r - triInt G c q r + triInt G c p r - triInt G c p q := by
  obtain ⟨h0, h1, h2, h3⟩ := fc_tetMap_vert c p q r
  unfold bdry3
  simp only [fc_tri3_pullF, h0, h1, h2, h3, Equiv.symm_apply_apply]

theorem isOpen_pullF_dom (c p q r : H) : IsOpen (tetMap c p q r ⁻¹' engineA_U6) := by
  refine engineA_isOpen_U6.preimage ?_
  unfold tetMap; fun_prop

/-- `tetMap` is smooth. -/
theorem fc_contDiff_tetMap (c p q r : H) : ContDiff ℝ ∞ (tetMap c p q r) := by
  unfold tetMap; fun_prop

/-- The derivative of the affine map `tetMap` is `tetLin`. -/
theorem fc_fderiv_tetMap (c p q r : H) (z : R3) : fderiv ℝ (tetMap c p q r) z = tetLin c p q r := by
  unfold tetMap
  rw [fderiv_const_add]
  exact ContinuousLinearMap.fderiv _

/-- **B2.** The pull-back is smooth where the point lies in `H°`: `engineA_flat_contDiffOn`
composed with the affine map `tetMap` (`ContDiffOn.comp`), then `compContinuousLinearMap` with a fixed linear map is
a continuous linear operation (`ContinuousAlternatingMap.compContinuousLinearMapCLM` or `IsBoundedLinearMap`). -/
theorem pullF_contDiffOn (G : Form2) (c p q r : H) :
    ContDiffOn ℝ ∞ (pullF G c p q r) (tetMap c p q r ⁻¹' engineA_U6) := by
  have h1 : ContDiffOn ℝ ∞ (fun z => engineA_flat G (tetMap c p q r z)) (tetMap c p q r ⁻¹' engineA_U6) :=
    (engineA_flat_contDiffOn G).comp (fc_contDiff_tetMap c p q r).contDiffOn (fun _ h => h)
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (tetLin c p q r)).contDiff.comp_contDiffOn h1

/-- **B2'.** The pull-back of a closed form is closed: Mathlib's `extDeriv_pullback`
with `f = tetMap` (affine, `fderiv = tetLin`: `HasFDerivAt` of `toE6 c + tetLin z`) and `engineA_flat_closed`. -/
theorem pullF_closed {G : Form2} (hG : TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 G = 0) (c p q r : H) :
    ∀ z ∈ tetMap c p q r ⁻¹' engineA_U6, extDeriv (pullF G c p q r) z = 0 := by
  intro z hz
  have hd : DifferentiableAt ℝ (engineA_flat G) (tetMap c p q r z) :=
    ((engineA_flat_contDiffOn G).contDiffAt (engineA_isOpen_U6.mem_nhds hz)).differentiableAt (by simp)
  have := extDeriv_pullback (x := z) (f := tetMap c p q r) (r := ∞) hd
    ((fc_contDiff_tetMap c p q r).contDiffAt) (by simp)
  have e : pullF G c p q r = fun x => (engineA_flat G (tetMap c p q r x)).compContinuousLinearMap
      (fderiv ℝ (tetMap c p q r) x) := by
    funext x; simp only [pullF, fc_fderiv_tetMap]
  rw [e, this, engineA_flat_closed hG _ hz]
  ext v; simp

/-- Each plane is closed. -/
theorem fc_isClosed_plane (F : Fam) (a b d : ℤ) : IsClosed (plane F a b d) := by
  have c1 := continuous_y1; have c2 := continuous_y2; have c3 := continuous_y3
  have c4 := continuous_y4; have c5 := continuous_y5; have c6 := continuous_y6
  cases F
  · exact (isClosed_eq c4 continuous_const).inter ((isClosed_eq c5 continuous_const).inter
      (isClosed_eq c6 continuous_const))
  · exact (isClosed_eq c2 continuous_const).inter ((isClosed_eq c3 continuous_const).inter
      (isClosed_eq c6 (by fun_prop)))
  · exact (isClosed_eq c2 continuous_const).inter ((isClosed_eq c5 continuous_const).inter
      (isClosed_eq c1 (by fun_prop)))
  · exact (isClosed_eq c3 continuous_const).inter ((isClosed_eq c4 continuous_const).inter
      (isClosed_eq c1 (by fun_prop)))

/-- A coordinate is bounded by the norm. -/
theorem fc_coord_bound (y : H) (k : Fin 6) : |(toE6 y).ofLp k| ≤ ‖toE6 y‖ := by
  simpa using PiLp.norm_apply_le (toE6 y) k

/-- There are finitely many families. -/
theorem fc_fam_finite : (Set.univ : Set Fam).Finite := by
  have : (Set.univ : Set Fam) = {Fam.F0, Fam.F3, Fam.F1, Fam.F2} := by
    ext F; cases F <;> simp
  rw [this]; exact Set.toFinite _

/-- The labels of the planes meeting the unit ball around `y₀` are bounded. -/
theorem fc_labels_bounded (y₀ : H) :
    ∃ N : ℤ, ∀ (y : H) (F : Fam) (a b d : ℤ), dist (toE6 y) (toE6 y₀) < 1 → y ∈ plane F a b d →
      -N ≤ a ∧ a ≤ N ∧ -N ≤ b ∧ b ≤ N ∧ -N ≤ d ∧ d ≤ N := by
  set M : ℝ := ‖toE6 y₀‖ + 1 with hM
  have hM1 : 1 ≤ M := by have := norm_nonneg (toE6 y₀); linarith
  refine ⟨⌈M + 2 * M ^ 2⌉, fun y F a b d hd hy => ?_⟩
  have hn : ‖toE6 y‖ ≤ M := by
    have := norm_le_norm_add_norm_sub' (toE6 y) (toE6 y₀)
    rw [dist_eq_norm] at hd
    have := norm_sub_norm_le (toE6 y) (toE6 y₀)
    linarith
  have b1 : |y.y1| ≤ M := (fc_coord_bound y 0).trans hn
  have b2 : |y.y2| ≤ M := (fc_coord_bound y 1).trans hn
  have b3 : |y.y3| ≤ M := (fc_coord_bound y 2).trans hn
  have b4 : |y.y4| ≤ M := (fc_coord_bound y 3).trans hn
  have b5 : |y.y5| ≤ M := (fc_coord_bound y 4).trans hn
  have b6 : |y.y6| ≤ M := (fc_coord_bound y 5).trans hn
  have hMM : M ≤ M + 2 * M ^ 2 := by nlinarith
  have hB : M + 2 * M ^ 2 ≤ (⌈M + 2 * M ^ 2⌉ : ℝ) := Int.le_ceil _
  -- real bounds
  have key : |(a : ℝ)| ≤ ⌈M + 2 * M ^ 2⌉ ∧ |(b : ℝ)| ≤ ⌈M + 2 * M ^ 2⌉ ∧ |(d : ℝ)| ≤ ⌈M + 2 * M ^ 2⌉ := by
    have p1 : ∀ u v : ℝ, |u| ≤ M → |v| ≤ M → |u * v| ≤ M ^ 2 := by
      intro u v hu hv
      rw [abs_mul, sq]
      exact mul_le_mul hu hv (abs_nonneg _) (by linarith)
    cases F <;> simp only [plane, Set.mem_ofPred_eq] at hy
    · obtain ⟨h4, h5, h6⟩ := hy
      refine ⟨?_, ?_, ?_⟩ <;> [rw [← h4]; rw [← h5]; rw [← h6]] <;> linarith
    · obtain ⟨h2, h3, h6⟩ := hy
      have : (d : ℝ) = y.y6 - y.y2 * y.y5 - y.y3 * y.y4 := by rw [h6, h2, h3]; ring
      refine ⟨by rw [← h2]; linarith, by rw [← h3]; linarith, ?_⟩
      rw [this]
      have := p1 _ _ b2 b5; have := p1 _ _ b3 b4
      have h := abs_sub (y.y6 - y.y2 * y.y5) (y.y3 * y.y4)
      have h' := abs_sub y.y6 (y.y2 * y.y5)
      linarith
    · obtain ⟨h2, h5, h1⟩ := hy
      have : (d : ℝ) = y.y1 - y.y2 * y.y3 := by rw [h1, h2]; ring
      refine ⟨by rw [← h2]; linarith, by rw [← h5]; linarith, ?_⟩
      rw [this]
      have := p1 _ _ b2 b3
      have h' := abs_sub y.y1 (y.y2 * y.y3)
      linarith
    · obtain ⟨h3, h4, h1⟩ := hy
      have : (d : ℝ) = y.y1 - y.y4 * y.y5 := by rw [h1, h4]; ring
      refine ⟨by rw [← h3]; linarith, by rw [← h4]; linarith, ?_⟩
      rw [this]
      have := p1 _ _ b4 b5
      have h' := abs_sub y.y1 (y.y4 * y.y5)
      linarith
  obtain ⟨ka, kb, kd⟩ := key
  have conv : ∀ x : ℤ, |(x : ℝ)| ≤ ⌈M + 2 * M ^ 2⌉ → -⌈M + 2 * M ^ 2⌉ ≤ x ∧ x ≤ ⌈M + 2 * M ^ 2⌉ := by
    intro x hx
    have : |x| ≤ ⌈M + 2 * M ^ 2⌉ := by exact_mod_cast hx
    exact abs_le.1 this
  obtain ⟨a1, a2⟩ := conv a ka
  obtain ⟨b1, b2⟩ := conv b kb
  obtain ⟨d1, d2⟩ := conv d kd
  exact ⟨a1, a2, b1, b2, d1, d2⟩

/-- **P3: the planes are isolated from each other.** Near a point of a plane there is no point of
another plane. Proof plan: the planes form a locally finite family of closed sets (cf. `isClosed_planeSet`; near
`y₀` the labels are bounded integers), pairwise disjoint (`lem_planes_c`), so the union of the OTHER planes is closed
and misses `y₀`; `Metric.isOpen_iff` on its complement. -/
theorem plane_isolated {Fm : Fam} {a b d : ℤ} (hpar : Fm.par a b d) {y₀ : H} (hy₀ : y₀ ∈ plane Fm a b d) :
    ∃ δ > 0, ∀ y, dist (toE6 y) (toE6 y₀) < δ → y ∈ planeSet → y ∈ plane Fm a b d := by
  classical
  obtain ⟨N, hN⟩ := fc_labels_bounded y₀
  let T : Set (Fam × ℤ × ℤ × ℤ) :=
    {i | i ≠ (Fm, a, b, d) ∧ i.1.par i.2.1 i.2.2.1 i.2.2.2 ∧ -N ≤ i.2.1 ∧ i.2.1 ≤ N ∧ -N ≤ i.2.2.1 ∧
      i.2.2.1 ≤ N ∧ -N ≤ i.2.2.2 ∧ i.2.2.2 ≤ N}
  have hTfin : T.Finite := by
    have : T ⊆ (Set.univ : Set Fam) ×ˢ (Set.Icc (-N) N ×ˢ (Set.Icc (-N) N ×ˢ Set.Icc (-N) N)) := by
      rintro i ⟨-, -, h1, h2, h3, h4, h5, h6⟩
      exact ⟨trivial, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
    exact (fc_fam_finite.prod ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod
      (Set.finite_Icc _ _)))).subset this
  set U : Set H := ⋃ i ∈ T, plane i.1 i.2.1 i.2.2.1 i.2.2.2 with hU
  have hUc : IsClosed U := hTfin.isClosed_biUnion fun i _ => fc_isClosed_plane _ _ _ _
  have hy₀U : y₀ ∉ U := by
    intro h
    obtain ⟨i, hi, hmem⟩ := Set.mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (lem_planes_c hpar hi.2.1 (fun h' => hi.1 (by
      obtain ⟨i1, i2, i3, i4⟩ := i
      simp only at h'
      rw [← h'.1, ← h'.2.1, ← h'.2.2.1, ← h'.2.2.2]))) hy₀ hmem
  have hopen : IsOpen (toE6 '' Uᶜ) := isOpenEmbedding_toE6.isOpenMap _ hUc.isOpen_compl
  obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.1 hopen (toE6 y₀) ⟨y₀, hy₀U, rfl⟩
  refine ⟨min δ' 1, lt_min hδ' one_pos, fun y hd hyP => ?_⟩
  have hd1 : dist (toE6 y) (toE6 y₀) < δ' := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : dist (toE6 y) (toE6 y₀) < 1 := lt_of_lt_of_le hd (min_le_right _ _)
  obtain ⟨F', a', b', d', hp', hy'⟩ := hyP
  by_cases hi : (F', a', b', d') = (Fm, a, b, d)
  · simp only [Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
    exact hy'
  · exfalso
    obtain ⟨y', hy'U, hyy⟩ := hball (Metric.mem_ball.2 hd1)
    have : y' = y := toE6.injective hyy
    subst this
    apply hy'U
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hN y' F' a' b' d' hd2 hy'
    exact Set.mem_iUnion₂.2 ⟨(F', a', b', d'), ⟨hi, hp', l1, l2, l3, l4, l5, l6⟩, hy'⟩

/-- `det3v` of the images under a linear map of `ℝ³` is multiplied by its determinant. -/
theorem fc_det3v_lin (N : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (x y z : Fin 3 → ℝ) :
    det3v (N x) (N y) (N z) = LinearMap.det N * det3v x y z := by
  have h : Matrix.of ![N x, N y, N z] = Matrix.of ![x, y, z] * (LinearMap.toMatrix' N).transpose := by
    ext i j
    have hN : ∀ (v : Fin 3 → ℝ) (j : Fin 3), N v j = ∑ k, LinearMap.toMatrix' N j k * v k := fun v j => by
      rw [show N v = Matrix.mulVec (LinearMap.toMatrix' N) v from by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']]; rfl
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hN, Fin.sum_univ_three] <;> ring
  unfold det3v
  rw [h, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix', mul_comm]

/-- The derivative of the transverse coordinates kills the directions of the plane. -/
theorem fc_kill {Fm : Fam} {a b d : ℤ} {y₀ : H} (hy₀ : y₀ ∈ plane Fm a b d) {X : H → (Fin 3 → ℝ)} {ε : ℝ}
    (hε : 0 < ε) (hX : ContDiff ℝ ∞ (X ∘ toE6.symm))
    (hzero : ∀ y, dist (toE6 y) (toE6 y₀) < ε → (X y = 0 ↔ y ∈ plane Fm a b d))
    (v : Fin 6 → ℝ) (hv : ellL Fm a b v = 0) :
    fderiv ℝ (X ∘ toE6.symm) (toE6 y₀) (WithLp.toLp 2 v) = 0 := by
  set V : E6 := WithLp.toLp 2 v with hV
  set f := X ∘ toE6.symm with hf
  set z : ℝ → E6 := fun t => toE6 y₀ + t • V with hz
  have hz0 : z 0 = toE6 y₀ := by simp [hz]
  have hzd : HasDerivAt z V 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add (toE6 y₀)
    simpa [hz] using this
  have hfd : HasFDerivAt f (fderiv ℝ f (toE6 y₀)) (z 0) := by
    rw [hz0]
    exact (hX.differentiable (by simp) _).hasFDerivAt
  have hg := hfd.comp_hasDerivAt (0 : ℝ) hzd
  have hcont : ContinuousAt z 0 := by
    have : Continuous z := by simp only [hz]; fun_prop
    exact this.continuousAt
  have hev : ∀ᶠ t in nhds (0 : ℝ), dist (z t) (toE6 y₀) < ε := by
    have := hcont.eventually (Metric.ball_mem_nhds (z 0) hε)
    rw [hz0] at this
    exact this
  have hzero' : (f ∘ z) =ᶠ[nhds 0] fun _ => 0 := by
    filter_upwards [hev] with t ht
    simp only [Function.comp, hf]
    have hmem : toE6.symm (z t) ∈ plane Fm a b d := by
      rw [mem_plane_iff, gamP, fa_crd_symm]
      have hc : ⇑(toE6 y₀) = crd y₀ := by simpa using (fa_crd_symm (toE6 y₀)).symm
      have : ⇑(z t) = crd y₀ + t • v := by
        simp [hz, hc, hV]
      rw [this, map_add, map_smul, hv, smul_zero, add_zero]
      have := (mem_plane_iff Fm a b d y₀).1 hy₀
      simpa [gamP] using this
    exact (hzero _ (by simpa using ht)).2 hmem
  have h2 := hg.unique ((hasDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)).congr_of_eventuallyEq hzero')
  simpa [hV] using h2

/-- **M1: the orientation of a monopole chart.** For the transverse coordinates `X` of
`MonopoleChart` at a plane point `y₀` and edge vectors on which `T_F(y₀) ≠ 0`: `T_F · det(dX u, dX v, dX w) > 0`
(the clause of `MonopoleChart` gives only `≥ 0`). Proof plan: `X` vanishes on the plane near `y₀`, so `dX(y₀)` kills
`ker ℓ` (the direction of the plane: `mem_plane_iff`, derivative along the lines `y₀ + t v`, `v ∈ ker ℓ`); hence
`dX(y₀) = N ∘ ℓ` with `N` invertible (`dX` surjective), so `det(dX u, dX v, dX w) = det N · det(ℓu, ℓv, ℓw)` and, by
`TF_eq_det`, `T_F · det(dX …) = sgnF · det N · det(ℓ …)²`; the clause at a triple with `det(ℓ …) ≠ 0` gives
`sgnF · det N > 0`. -/
theorem monopole_sign {Fm : Fam} {a b d : ℤ} {y₀ : H} (hy₀ : y₀ ∈ plane Fm a b d) {X : H → (Fin 3 → ℝ)} {ε : ℝ}
    (hε : 0 < ε) (hX : ContDiff ℝ ∞ (X ∘ toE6.symm))
    (hzero : ∀ y, dist (toE6 y) (toE6 y₀) < ε → (X y = 0 ↔ y ∈ plane Fm a b d))
    (hsurj : Function.Surjective (fderiv ℝ (X ∘ toE6.symm) (toE6 y₀)))
    (hor : ∀ u v w : E6, 0 ≤ TF Fm y₀ (fun i => EuclideanSpace.proj i u) (fun i => EuclideanSpace.proj i v)
        (fun i => EuclideanSpace.proj i w) *
        Matrix.det (Matrix.of ![fderiv ℝ (X ∘ toE6.symm) (toE6 y₀) u,
          fderiv ℝ (X ∘ toE6.symm) (toE6 y₀) v, fderiv ℝ (X ∘ toE6.symm) (toE6 y₀) w]))
    {u v w : E6} (hT : TF Fm y₀ (fun i => EuclideanSpace.proj i u) (fun i => EuclideanSpace.proj i v)
        (fun i => EuclideanSpace.proj i w) ≠ 0) :
    0 < TF Fm y₀ (fun i => EuclideanSpace.proj i u) (fun i => EuclideanSpace.proj i v)
        (fun i => EuclideanSpace.proj i w) *
      Matrix.det (Matrix.of ![fderiv ℝ (X ∘ toE6.symm) (toE6 y₀) u,
        fderiv ℝ (X ∘ toE6.symm) (toE6 y₀) v, fderiv ℝ (X ∘ toE6.symm) (toE6 y₀) w]) := by
  set D := fderiv ℝ (X ∘ toE6.symm) (toE6 y₀) with hD
  let D' : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    D.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).symm.toLinearMap
  have hD'apply : ∀ x, D' x = D (WithLp.toLp 2 x) := fun x => rfl
  have hDu : ∀ u : E6, D u = D' (fun i => EuclideanSpace.proj i u) := fun u => by
    rw [hD'apply]; rfl
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (ellL Fm a b)
    (LinearMap.range_eq_top.2 (fa_ellL_surj Fm a b))
  set N : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := D' ∘ₗ s with hNdef
  have hN : ∀ x, D' x = N (ellL Fm a b x) := by
    intro x
    have h0 : ellL Fm a b (x - s (ellL Fm a b x)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun hs (ellL Fm a b x)).symm
    have h1 := fc_kill hy₀ hε hX hzero _ h0
    rw [← hD'apply, map_sub, sub_eq_zero] at h1
    exact h1
  have hsg : sgnF Fm ≠ 0 := by cases Fm <;> simp [sgnF]
  have hprod : ∀ u v w : E6,
      TF Fm y₀ (fun i => EuclideanSpace.proj i u) (fun i => EuclideanSpace.proj i v)
        (fun i => EuclideanSpace.proj i w) * Matrix.det (Matrix.of ![D u, D v, D w]) =
      sgnF Fm * LinearMap.det N * (det3v (ellL Fm a b fun i => EuclideanSpace.proj i u)
        (ellL Fm a b fun i => EuclideanSpace.proj i v) (ellL Fm a b fun i => EuclideanSpace.proj i w)) ^ 2 := by
    intro u v w
    rw [TF_eq_det hy₀, hDu, hDu, hDu, hN, hN, hN]
    have := fc_det3v_lin N (ellL Fm a b fun i => EuclideanSpace.proj i u)
      (ellL Fm a b fun i => EuclideanSpace.proj i v) (ellL Fm a b fun i => EuclideanSpace.proj i w)
    unfold det3v at this ⊢
    rw [this]; ring
  have hdetD : ∀ u v w : E6, Matrix.det (Matrix.of ![D u, D v, D w]) =
      LinearMap.det N * det3v (ellL Fm a b fun i => EuclideanSpace.proj i u)
        (ellL Fm a b fun i => EuclideanSpace.proj i v) (ellL Fm a b fun i => EuclideanSpace.proj i w) := by
    intro u v w
    rw [hDu, hDu, hDu, hN, hN, hN]
    exact fc_det3v_lin N _ _ _
  -- a triple with det = 1
  obtain ⟨u0, hu0⟩ := hsurj (Pi.single 0 1)
  obtain ⟨v0, hv0⟩ := hsurj (Pi.single 1 1)
  obtain ⟨w0, hw0⟩ := hsurj (Pi.single 2 1)
  have h1 : Matrix.det (Matrix.of ![D u0, D v0, D w0]) = 1 := by
    rw [hu0, hv0, hw0]
    have : Matrix.of ![(Pi.single 0 1 : Fin 3 → ℝ), Pi.single 1 1, Pi.single 2 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [this, Matrix.det_one]
  have hA0 := hdetD u0 v0 w0
  rw [h1] at hA0
  have hdN : LinearMap.det N ≠ 0 := fun h => by rw [h, zero_mul] at hA0; exact one_ne_zero hA0
  have hA0ne : det3v (ellL Fm a b fun i => EuclideanSpace.proj i u0)
      (ellL Fm a b fun i => EuclideanSpace.proj i v0) (ellL Fm a b fun i => EuclideanSpace.proj i w0) ≠ 0 :=
    fun h => by rw [h, mul_zero] at hA0; exact one_ne_zero hA0
  have hk : 0 < sgnF Fm * LinearMap.det N := by
    have h := hor u0 v0 w0
    rw [hprod] at h
    have hpos : 0 < (det3v (ellL Fm a b fun i => EuclideanSpace.proj i u0)
      (ellL Fm a b fun i => EuclideanSpace.proj i v0) (ellL Fm a b fun i => EuclideanSpace.proj i w0)) ^ 2 :=
      by positivity
    have : 0 ≤ sgnF Fm * LinearMap.det N := by
      by_contra hneg
      replace hneg := not_le.1 hneg
      nlinarith
    exact lt_of_le_of_ne this (fun h' => mul_ne_zero hsg hdN h'.symm)
  rw [hprod]
  have hAne : det3v (ellL Fm a b fun i => EuclideanSpace.proj i u)
      (ellL Fm a b fun i => EuclideanSpace.proj i v) (ellL Fm a b fun i => EuclideanSpace.proj i w) ≠ 0 := by
    intro h
    apply hT
    rw [TF_eq_det hy₀, h, mul_zero]
  exact mul_pos hk (by positivity)

/-- `tetMap` is continuous. -/
theorem fc_continuous_tetMap (c p q r : H) : Continuous (tetMap c p q r) :=
  (fc_contDiff_tetMap c p q r).continuous

/-- `tetMap` has derivative `tetLin`. -/
theorem fc_hasFDerivAt_tetMap (c p q r : H) (z : R3) :
    HasFDerivAt (tetMap c p q r) (tetLin c p q r) z := by
  have := ((fc_contDiff_tetMap c p q r).differentiable (by simp) z).hasFDerivAt
  rwa [fc_fderiv_tetMap] at this

/-- Chain rule for the transverse coordinates composed with `tetMap`. -/
theorem fc_fderiv_Y {X : H → (Fin 3 → ℝ)} (hX : ContDiff ℝ ∞ (X ∘ toE6.symm)) (c p q r : H) (z : R3) :
    fderiv ℝ (fun z => (X ∘ toE6.symm) (tetMap c p q r z)) z =
      (fderiv ℝ (X ∘ toE6.symm) (tetMap c p q r z)).comp (tetLin c p q r) := by
  have h1 := (hX.differentiable (by simp) (tetMap c p q r z)).hasFDerivAt
  exact (h1.comp z (fc_hasFDerivAt_tetMap c p q r z)).fderiv

/-- `tetLin` on the basis vectors is the edge vectors. -/
theorem fc_tetLin_edges (c p q r : H) :
    tetLin c p q r (eR 0) = toE6 p - toE6 c ∧ tetLin c p q r (eR 1) = toE6 q - toE6 c ∧
      tetLin c p q r (eR 2) = toE6 r - toE6 c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [tetLin, eR]

/-- The coordinates of an edge vector as `vsub`. -/
theorem fc_proj_sub (p c : H) : (fun i => EuclideanSpace.proj i (toE6 p - toE6 c)) = vsub p c := by
  funext i; fin_cases i <;> rfl

/-- The determinant of the Jacobian of the pulled-back transverse coordinates. -/
theorem fc_det_Y (D : E6 →L[ℝ] (Fin 3 → ℝ)) (c p q r : H) :
    (D.comp (tetLin c p q r)).det =
      Matrix.det (Matrix.of ![D (toE6 p - toE6 c), D (toE6 q - toE6 c), D (toE6 r - toE6 c)]) := by
  obtain ⟨e0, e1, e2⟩ := fc_tetLin_edges c p q r
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', ← Matrix.det_transpose]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix'_apply, Matrix.transpose_apply, ← e0, ← e1, ← e2, eR]

/-- **B3: a hit is a `Monopole3`.** Proof plan: `hF.monopole` at the hit gives `ε, X, G`;
shrink to `δ = min ε δ'` with `plane_isolated`; take `ρ` with `tetMap (B(z0, ρ)) ⊆ B(toE6 y, δ)` (continuity),
`β z = (G (tetMap z)).compContinuousLinearMap tetLin`, `Y = (X ∘ toE6.symm) ∘ tetMap`. For `z ≠ z0` in the ball the point
is off the plane (`plane_param_unique`, `affComb3_eq_tetMap`), hence in `H°` (`plane_isolated`) and `Y z ≠ 0`; the
formula of `Monopole3` is the formula of `MonopoleChart` with the chain rule `DY = dX ∘ tetLin` (`fderiv_comp`,
`monoVal`, `engineA_formAt_eq`); `det DY(z0) = det(dX(p − c), dX(q − c), dX(r − c))` (matrix of `DY` in the standard
basis is the transpose of `Matrix.of ![…]`, `Matrix.det_transpose`, `LinearMap.det_toMatrix'`), whose product with
`sgnTF` is positive by `monopole_sign` (with `fun i => proj i (toE6 p − toE6 c) = vsub p c`). -/
theorem pullF_monopole {gs : ℝ} {F : Form2} (hF : ChargeForm gs F) {c p q r : H} {Fm : Fam} {a b d : ℤ}
    (hpar : Fm.par a b d) {y : H} (hyP : y ∈ plane Fm a b d)
    (hT : TF Fm y (vsub p c) (vsub q c) (vsub r c) ≠ 0) {z0 : R3} (hz0 : tetMap c p q r z0 = toE6 y) :
    Monopole3 gs (pullF F c p q r) (tetMap c p q r ⁻¹' engineA_U6) z0 (sgnTF c p q r (Fm, y)) := by
  obtain ⟨ε, hε, X, G, hXd, hGd, hloc, hor, hform⟩ := hF.monopole Fm a b d hpar y hyP
  obtain ⟨δ', hδ', hiso⟩ := plane_isolated hpar hyP
  set δ := min ε δ' with hδ
  have hδpos : 0 < δ := lt_min hε hδ'
  have hlocy := hloc y (by simpa using hε)
  have hXy : X y = 0 := hlocy.1.2 hyP
  -- the ball
  have hopen : IsOpen (tetMap c p q r ⁻¹' ball (toE6 y) δ) := isOpen_ball.preimage (fc_continuous_tetMap c p q r)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen z0 (by simp [hz0, hδpos])
  -- facts for z in the ball
  have hdist : ∀ z ∈ ball z0 ρ, dist (toE6 (toE6.symm (tetMap c p q r z))) (toE6 y) < δ := by
    intro z hz
    have := hball hz
    simpa using this
  have hyz0 : y = toE6.symm (tetMap c p q r z0) := by rw [hz0]; simp
  have hne : ∀ z ∈ ball z0 ρ, z ≠ z0 → toE6.symm (tetMap c p q r z) ∉ plane Fm a b d := by
    intro z hz hzz hpl
    apply hzz
    refine Eq.symm (plane_param_unique (c := c) (p := p) (q := q) (r := r) (F := Fm) (a := a) (b := b) (d := d) (z := z0) (z' := z) ?_ ?_ ?_)
    · rw [affComb3_eq_tetMap, ← hyz0]; exact hyP
    · rw [affComb3_eq_tetMap]; exact hpl
    · rw [affComb3_eq_tetMap, ← hyz0]; exact hT
  have hHc : ∀ z ∈ ball z0 ρ, z ≠ z0 → toE6.symm (tetMap c p q r z) ∈ Hcirc := by
    intro z hz hzz hmem
    exact hne z hz hzz (hiso _ (lt_of_lt_of_le (hdist z hz) (min_le_right _ _)) hmem)
  refine ⟨?_, ρ, hρ, fun z => (G (tetMap c p q r z)).compContinuousLinearMap (tetLin c p q r),
    fun z => (X ∘ toE6.symm) (tetMap c p q r z), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sgnTF; split_ifs <;> simp
  · exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM (tetLin c p q r)).contDiff.comp
      (hGd.comp (fc_contDiff_tetMap c p q r))).contDiffOn
  · exact (hXd.comp (fc_contDiff_tetMap c p q r)).contDiffOn
  · simp [hz0, hXy]
  · intro z hz hzz
    refine ⟨hHc z hz hzz, ?_⟩
    intro h0
    have hh : X (toE6.symm (tetMap c p q r z)) = 0 := h0
    have hl := hloc (toE6.symm (tetMap c p q r z))
      (lt_of_lt_of_le (hdist z hz) (min_le_left _ _))
    exact hne z hz hzz (hl.1.1 hh)
  · show 0 < (sgnTF c p q r (Fm, y) : ℝ) * (fderiv ℝ (fun z => (X ∘ toE6.symm) (tetMap c p q r z)) z0).det
    rw [fc_fderiv_Y hXd, hz0, fc_det_Y]
    have hs := monopole_sign hyP hε hXd (fun y' h => (hloc y' h).1) hlocy.2.2
      (hor y hyP (by simpa using hε)) (u := toE6 p - toE6 c) (v := toE6 q - toE6 c) (w := toE6 r - toE6 c)
      (by rw [fc_proj_sub, fc_proj_sub, fc_proj_sub]; exact hT)
    rw [fc_proj_sub, fc_proj_sub, fc_proj_sub] at hs
    unfold sgnTF
    split_ifs with h
    · simp only [Int.cast_one, one_mul]
      by_contra hneg
      nlinarith
    · simp only [Int.cast_neg, Int.cast_one]
      have hlt : TF Fm y (vsub p c) (vsub q c) (vsub r c) < 0 :=
        lt_of_le_of_ne (not_lt.1 h) hT
      by_contra hneg
      nlinarith
  · intro z hz hzz u v
    have hy' := hHc z hz hzz
    have hd : dist (toE6 (toE6.symm (tetMap c p q r z))) (toE6 y) < ε :=
      lt_of_lt_of_le (hdist z hz) (min_le_left _ _)
    have hf := hform _ hy' hd (tetLin c p q r u) (tetLin c p q r v)
    have e1 : pullF F c p q r z ![u, v] =
        F.val ⟨toE6.symm (tetMap c p q r z), hy'⟩ ![tetLin c p q r u, tetLin c p q r v] := by
      simp only [pullF, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have : (⇑(tetLin c p q r) ∘ ![u, v]) = ![tetLin c p q r u, tetLin c p q r v] := by
        ext i; fin_cases i <;> rfl
      rw [this]
      unfold engineA_flat
      congr 1
      exact dif_pos hy'
    rw [e1, hf]
    simp only [monoVal, Equiv.apply_symm_apply, fc_fderiv_Y hXd, ContinuousLinearMap.comp_apply, euc3,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have : (⇑(tetLin c p q r) ∘ ![u, v]) = ![tetLin c p q r u, tetLin c p q r v] := by
      ext i; fin_cases i <;> rfl
    rw [this]
    simp only [Function.comp_apply]
    ring

/-- Points of the parameter simplex parametrise points of the closed tetrahedron. -/
theorem tetMap_mem_tetSet {c p q r : H} {z : R3} (hz : z ∈ stdTet) :
    toE6.symm (tetMap c p q r z) ∈ tetSet c p q r := by
  obtain ⟨h0, h1, h2, h3⟩ := hz
  exact ⟨z 0, z 1, z 2, h0, h1, h2, h3, (affComb3_eq_tetMap c p q r z).symm⟩

/-- Interior points of the tetrahedron have parameters in the open simplex. -/
theorem exists_param {c p q r y : H} (hy : y ∈ tetOpen c p q r) :
    ∃ z ∈ stdTetOpen, tetMap c p q r z = toE6 y := by
  obtain ⟨s, t, u, h0, h1, h2, h3, rfl⟩ := hy
  refine ⟨![s, t, u], ⟨by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3⟩, ?_⟩
  rw [tetMap_apply]
  ext i
  fin_cases i <;> simp [affComb3]

/-- Distinct hits have distinct parameters: a point lies on planes of only one family
(`lem_planes_c`), so `(F, y) ↦ y` is injective on the hits; and `toE6` is injective (`List.Nodup.map_on`). -/
theorem hits_param_nodup {c p q r : H} {hits : List (Fam × H)} (hnd : hits.Nodup)
    (hpl : ∀ h ∈ hits, ∃ a b d : ℤ, h.1.par a b d ∧ h.2 ∈ plane h.1 a b d) (prm : H → R3)
    (hprm : ∀ h ∈ hits, tetMap c p q r (prm h.2) = toE6 h.2) : (hits.map fun h => prm h.2).Nodup := by
  refine hnd.map_on fun x hx y hy hxy => ?_
  have h2 : x.2 = y.2 := by
    apply toE6.injective
    rw [← hprm x hx, ← hprm y hy]
    rw [hxy]
  obtain ⟨a, b, d, hp, hm⟩ := hpl x hx
  obtain ⟨a', b', d', hp', hm'⟩ := hpl y hy
  have h1 : x.1 = y.1 := by
    by_contra hne
    exact Set.disjoint_left.1 (lem_planes_c hp hp' (fun h => hne h.1)) hm (h2 ▸ hm')
  exact Prod.ext h1 h2

/-- A sum over a list as a sum over its indices (`List.sum_ofFn`, `List.ofFn_get`). -/
theorem sum_map_get (S : Chain2) (g : ℤ × H × H × H → ℝ) :
    (S.map g).sum = ∑ i : Fin S.length, g (S.get i) := by
  rw [← List.sum_ofFn]
  congr 1
  have := List.ofFn_getElem_eq_map S g
  simpa [List.get_eq_getElem] using this.symm

/-- Regrouping the cone count by triangles (induction on `hits`, `Finset.sum_ite_eq`). -/
theorem hits_regroup (S : Chain2) (hits : List (Fin S.length × Fam × H)) (f : Fin S.length × Fam × H → ℤ) :
    ∑ i : Fin S.length, ((S.get i).1 : ℝ) * (((hits.filter fun h => h.1 = i).map f).sum : ℝ) =
      (((hits.map fun h => (S.get h.1).1 * f h).sum : ℤ) : ℝ) := by
  induction hits with
  | nil => simp
  | cons h t ih =>
    have e : ∀ i : Fin S.length, (((h :: t).filter fun h => h.1 = i).map f).sum
        = (if h.1 = i then f h else 0) + ((t.filter fun h => h.1 = i).map f).sum := by
      intro i
      by_cases hi : h.1 = i
      · simp [List.filter_cons, hi]
      · simp [List.filter_cons, hi]
    simp_rw [e]
    simp only [Int.cast_add, Int.cast_ite, Int.cast_zero, mul_add, List.map_cons, List.sum_cons, Int.cast_mul]
    rw [Finset.sum_add_distrib, ih]
    simp [mul_ite]

/-- The parameter of a point of the open tetrahedron (junk `0` otherwise). -/
noncomputable def prm (c p q r : H) (y : H) : R3 :=
  open Classical in if h : ∃ z ∈ stdTetOpen, tetMap c p q r z = toE6 y then h.choose else 0

theorem prm_spec {c p q r y : H} (hy : y ∈ tetOpen c p q r) :
    prm c p q r y ∈ stdTetOpen ∧ tetMap c p q r (prm c p q r y) = toE6 y := by
  have h := exists_param hy
  unfold prm
  rw [dif_pos h]
  exact h.choose_spec

/-! ### The flux through one tetrahedron, and through a closed surface -/

/-- **The flux through the boundary of one cone tetrahedron**: with the hits of
`[c, p, q, r]` listed as in `ConeCount`, `∫_{∂[c,p,q,r]} F = −8π g_s Σ_hits sign T_F`. -/
theorem tet_flux {gs : ℝ} {F : Form2} (hF : ChargeForm gs F) (c p q r : H) (hits : List (Fam × H))
    (hcov : ∀ y ∈ tetSet c p q r, y ∈ planeSet → ∃ Fm, (Fm, y) ∈ hits)
    (hhit : ∀ h ∈ hits, h.2 ∈ tetOpen c p q r ∧ (∃ a b d : ℤ, h.1.par a b d ∧ h.2 ∈ plane h.1 a b d) ∧
      TF h.1 h.2 (vsub p c) (vsub q c) (vsub r c) ≠ 0)
    (hnd : hits.Nodup) :
    triInt F p q r - triInt F c q r + triInt F c p r - triInt F c p q =
      -8 * Real.pi * gs * ((hits.map (sgnTF c p q r)).sum : ℝ) := by
  classical
  set O := tetMap c p q r ⁻¹' engineA_U6 with hO
  set L : List (R3 × ℤ) := hits.map fun h => (prm c p q r h.2, sgnTF c p q r h) with hL
  have hLfst : L.map Prod.fst = hits.map fun h => prm c p q r h.2 := by
    simp [hL, Function.comp_def]
  have hLsnd : L.map Prod.snd = hits.map (sgnTF c p q r) := by
    simp [hL, Function.comp_def]
  have hprm : ∀ h ∈ hits, prm c p q r h.2 ∈ stdTetOpen ∧ tetMap c p q r (prm c p q r h.2) = toE6 h.2 :=
    fun h hh => prm_spec (hhit h hh).1
  have hcov' : ∀ z ∈ stdTet, z ∈ O ∨ z ∈ L.map Prod.fst := by
    intro z hz
    by_cases hzO : z ∈ O
    · exact Or.inl hzO
    · right
      set y := toE6.symm (tetMap c p q r z) with hy
      have hyP : y ∈ planeSet := by
        by_contra hy'
        exact hzO hy'
      obtain ⟨Fm, hFm⟩ := hcov y (tetMap_mem_tetSet hz) hyP
      rw [hLfst]
      refine List.mem_map.2 ⟨(Fm, y), hFm, ?_⟩
      obtain ⟨-, ⟨a, b, d, -, hyF⟩, hT⟩ := hhit _ hFm
      have e1 : affComb3 c p q r (prm c p q r y 0) (prm c p q r y 1) (prm c p q r y 2) = y := by
        rw [affComb3_eq_tetMap, (hprm _ hFm).2]; simp
      have e2 : affComb3 c p q r (z 0) (z 1) (z 2) = y := by rw [affComb3_eq_tetMap]
      have hyF' : y ∈ plane Fm a b d := hyF
      exact plane_param_unique (F := Fm) (a := a) (b := b) (d := d) (e1 ▸ hyF') (e2 ▸ hyF')
        (by rw [e1]; exact hT)
  have hnd' : (L.map Prod.fst).Nodup := by
    rw [hLfst]
    exact hits_param_nodup hnd (fun h hh => (hhit h hh).2.1) _ (fun h hh => (hprm h hh).2)
  have hmon : ∀ j ∈ L, j.1 ∈ stdTetOpen ∧ Monopole3 gs (pullF F c p q r) O j.1 j.2 := by
    intro j hj
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hj
    obtain ⟨-, ⟨a, b, d, hpar, hyF⟩, hT⟩ := hhit h hh
    exact ⟨(hprm h hh).1, pullF_monopole hF hpar hyF hT (hprm h hh).2⟩
  have hclosed := pullF_closed hF.closed c p q r
  have hae : (fun z => extDeriv (pullF F c p q r) z vE) =ᵐ[volume.restrict stdTet] 0 := by
    have hfin : volume ({z | z ∈ L.map Prod.fst} : Set R3) = 0 := (List.finite_toSet _).measure_zero _
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_stdTet]
    refine (measure_eq_zero_iff_ae_notMem.1 hfin).mono fun z hz hzT => ?_
    rcases hcov' z hzT with hzO | hzL
    · simp [hclosed z hzO]
    · exact absurd hzL hz
  have hint : IntegrableOn (fun z => extDeriv (pullF F c p q r) z vE) stdTet :=
    (integrable_zero _ _ _).congr hae.symm
  have key := bdry3_eq gs L _ O (isOpen_pullF_dom c p q r) (pullF_contDiffOn F c p q r) hcov' hnd' hmon hint
  rw [integral_congr_ae hae, hLsnd, bdry3_pullF] at key
  simpa using key

/-- **`flux_cone`** of `PrequantumAnalytic.lean`, same statement (from `plInt_cone_boundary`, `tet_flux`
and the regrouping lemmas). -/
theorem _root_.EinsteinSmallDiameter.Construction.PrequantumCert.flux_cone' {gs : ℝ} {F : Form2}
    (hF : ChargeForm gs F) {S : Chain2} (hS : S.IsClosed)
    (hSH : S.InHcirc) {c : H} {n : ℤ} (hc : ConeCount c S n) :
    plInt F S = -8 * Real.pi * gs * n := by
  classical
  obtain ⟨hits, hcov, hhit, hnd, rfl⟩ := hc
  set f : Fin S.length × Fam × H → ℤ := fun h =>
    sgnTF c (S.get h.1).2.1 (S.get h.1).2.2.1 (S.get h.1).2.2.2 h.2 with hf
  have key : ∀ i : Fin S.length,
      triInt F (S.get i).2.1 (S.get i).2.2.1 (S.get i).2.2.2 - triInt F c (S.get i).2.2.1 (S.get i).2.2.2 +
        triInt F c (S.get i).2.1 (S.get i).2.2.2 - triInt F c (S.get i).2.1 (S.get i).2.2.1 =
      -8 * Real.pi * gs * (((hits.filter fun h => h.1 = i).map f).sum : ℝ) := by
    intro i
    have hmem : ∀ h ∈ hits.filter (fun h => h.1 = i), h ∈ hits ∧ h.1 = i := fun h hh => by
      simpa using List.mem_filter.1 hh
    rw [tet_flux hF c _ _ _ ((hits.filter fun h => h.1 = i).map (·.2)) ?_ ?_ ?_, List.map_map]
    · congr 3
      refine List.map_congr_left fun h hh => ?_
      obtain ⟨-, hi⟩ := hmem h hh
      simp [hf, Function.comp_def, hi]
    · intro y hy hyP
      obtain ⟨Fm, hFm⟩ := hcov i y hy hyP
      exact ⟨Fm, List.mem_map.2 ⟨(i, Fm, y), List.mem_filter.2 ⟨hFm, by simp⟩, rfl⟩⟩
    · intro h hh
      obtain ⟨h', hh', rfl⟩ := List.mem_map.1 hh
      obtain ⟨hh'', hi⟩ := hmem h' hh'
      have := hhit h' hh''
      rw [hi] at this
      exact this
    · refine (hnd.filter _).map_on fun x hx y hy hxy => ?_
      obtain ⟨-, hxi⟩ := hmem x hx
      obtain ⟨-, hyi⟩ := hmem y hy
      exact Prod.ext (hxi.trans hyi.symm) hxy
  rw [plInt_cone_boundary F c hS, sum_map_get]
  simp_rw [key]
  have hr := hits_regroup S hits f
  have e : (hits.map fun h => (S.get h.1).1 * f h) = (hits.map fun h => (S.get h.1).1 *
      if 0 < TF h.2.1 h.2.2 (vsub (S.get h.1).2.1 c) (vsub (S.get h.1).2.2.1 c) (vsub (S.get h.1).2.2.2 c)
      then (1 : ℤ) else -1) := rfl
  rw [← e, ← hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **`flux_integral`** of `PrequantumAnalytic.lean`, same statement, from `flux_cone'` and
`exists_transverse_apex'` (for `PrequantumMain.lean`, which can import this file). -/
theorem _root_.EinsteinSmallDiameter.Construction.PrequantumCert.flux_integral' {gs : ℝ} {F : Form2}
    (hF : ChargeForm gs F) {S : Chain2} (hS : S.IsClosed)
    (hSH : S.InHcirc) : ∃ n : ℤ, plInt F S = 8 * Real.pi * gs * n := by
  obtain ⟨c, n, hc⟩ := exists_transverse_apex' hS hSH
  exact ⟨-n, by rw [flux_cone' hF hS hSH hc]; push_cast; ring⟩

end EinsteinSmallDiameter.Construction.PrequantumCert.Flux
