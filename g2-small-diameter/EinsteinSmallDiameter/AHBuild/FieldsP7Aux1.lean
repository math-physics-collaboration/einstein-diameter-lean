import EinsteinSmallDiameter.AHBuild.FieldsP4Aux1

/-!
# Fields, lemma P7 (`principal_dense`): the principal orbits are dense

Stated for an arbitrary `r` equal to `rOfMu ∘ muOfS ∘ Sinv` (`rY` lives in `Fields.lean`, which this file
must not import). Route: for `y ∈ AHY`, `Sinv y = Q Λ(ε₀) Qᵀ` with `ε₀ = √μ ∈ [0, 1)` (G-spec); the curve
`ε ↦ stereo(Q Λ(ε) Qᵀ)` is continuous at `ε₀`, lies in `Yset` for `ε² < 1`, has `r = rOfMu ε² > π` for
`ε ∈ (0, 1)`, and equals `y` at `ε₀`; its limit along `ε → ε₀⁺` puts `y` in the closure (topology of
`AHY` = subspace topology of `Yset ⊂ E4`).
-/

open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical Filter Topology

namespace EinsteinSmallDiameter.AHBuild.FieldsP7Aux1

open EinsteinSmallDiameter.AHBuild.FieldsP4Aux1

/-- The curve `ε ↦ Q Λ(ε) Qᵀ` in `M3`. -/
noncomputable def curveM (Q : SO3) (ε : ℝ) : M3 := mmul (mmul (ofSO3 Q) (LamK1 ε)) (mT (ofSO3 Q))

theorem continuous_LamK1 : Continuous fun ε : ℝ => LamK1 ε := by
  have h : (fun ε : ℝ => LamK1 ε) = fun ε i j =>
      if i = j then ![lamTop (ε ^ 2), -lamTop (ε ^ 2) / 2 + alphaC * ε,
        -lamTop (ε ^ 2) / 2 - alphaC * ε] i else 0 := by
    funext ε
    unfold LamK1 mdiag
    rfl
  rw [h]
  have hl : Continuous fun ε : ℝ => lamTop (ε ^ 2) := by
    unfold lamTop
    fun_prop
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases hij : i = j
  · simp only [hij, ite_true]
    fin_cases j
    · exact hl
    · show Continuous fun ε : ℝ => -lamTop (ε ^ 2) / 2 + alphaC * ε
      exact (hl.neg.div_const 2).add (continuous_const.mul continuous_id)
    · show Continuous fun ε : ℝ => -lamTop (ε ^ 2) / 2 - alphaC * ε
      exact (hl.neg.div_const 2).sub (continuous_const.mul continuous_id)
  · simp only [hij, ite_false]
    exact continuous_const

theorem continuous_curveM (Q : SO3) : Continuous (curveM Q) := by
  have hL : ∀ l k : Fin 3, Continuous fun ε : ℝ => LamK1 ε l k := fun l k =>
    (continuous_apply_apply l k).comp continuous_LamK1
  unfold curveM mmul mT
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fun_prop

theorem sq_lt_one_of {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) : ε ^ 2 < 1 := by nlinarith

theorem onS4_curveM (Q : SO3) {ε : ℝ} (hε : ε ^ 2 < 1) : OnS4 (curveM Q ε) :=
  onS4_conj Q (onS4_LamK1 (le_of_lt (lt_trans hε (by norm_num))))

theorem mdet_curveM (Q : SO3) {ε : ℝ} (hε : ε ^ 2 < 1) :
    -1 / (3 * Real.sqrt 6) < mdet (curveM Q ε) := by
  have h : mdet (curveM Q ε) = mdet (LamK1 ε) := mdet_cjg (isOrth_ofSO3 Q) (LamK1 ε)
  rw [h, mdet_LamK1]
  exact cubic_gt (lamTop_gt hε)

theorem Sinv_stereo_curveM (Q : SO3) {ε : ℝ} (hε : ε ^ 2 < 1) :
    Sinv (stereo (curveM Q ε)) = curveM Q ε :=
  Sinv_stereo_of_mdet_ne (onS4_curveM Q hε) (ne_of_gt (mdet_curveM Q hε))

theorem stereo_curveM_mem (Q : SO3) {ε : ℝ} (hε : ε ^ 2 < 1) : stereo (curveM Q ε) ∈ Yset := by
  show -1 / (3 * Real.sqrt 6) < mdet (Sinv (stereo (curveM Q ε)))
  rw [Sinv_stereo_curveM Q hε]
  exact mdet_curveM Q hε

theorem rOfMu_curveM (Q : SO3) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Real.pi < rOfMu (muOfS (Sinv (stereo (curveM Q ε)))) := by
  have hε := sq_lt_one_of h0.le h1
  rw [Sinv_stereo_curveM Q hε]
  have h : muOfS (curveM Q ε) = muOfS (LamK1 ε) := muOfS_cjg (isOrth_ofSO3 Q) (LamK1 ε)
  rw [h, muOfS_LamK1 hε]
  exact pi_lt_rOfMu (by positivity) hε

/-- The curve in `Yset`, `ε ↦ stereo(Q Λ(ε) Qᵀ)` for `ε ∈ [0, 1)` (`y₀` elsewhere). -/
noncomputable def curvePt (Q : SO3) (y0 : ↥Yset) (ε : ℝ) : ↥Yset := by
  classical
  exact if h : 0 ≤ ε ∧ ε < 1 then ⟨stereo (curveM Q ε), stereo_curveM_mem Q (sq_lt_one_of h.1 h.2)⟩
    else y0

theorem curvePt_val (Q : SO3) (y0 : ↥Yset) {ε : ℝ} (h : 0 ≤ ε ∧ ε < 1) :
    (curvePt Q y0 ε : E4) = stereo (curveM Q ε) := by
  unfold curvePt
  rw [dif_pos h]

/-- **P7** for any `r = rOfMu ∘ muOfS ∘ Sinv`. -/
theorem principal_dense_of (r : AHY → ℝ) (hr : ∀ y, r y = rOfMu (muOfS (Sinv (toE4 y)))) :
    Dense {y : AHY | Real.pi < r y} := by
  intro y
  have hon := onS4_Sinv (toE4 y)
  have hdet := mdet_gt_of_mem (show ↥Yset from y).2
  obtain ⟨Q, hQ⟩ := spec_exists_SO3 hon.1 hon.2.1 hon.2.2 hdet
  obtain ⟨hμ0, hμ1⟩ := spec_muOfS_mem hon.1 hon.2.1 hon.2.2 hdet
  set ε0 := Real.sqrt (muOfS (Sinv (toE4 y))) with hε0
  have hε00 : 0 ≤ ε0 := Real.sqrt_nonneg _
  have hε01 : ε0 < 1 := by
    rw [hε0, Real.sqrt_lt' (by norm_num)]
    simpa using hμ1
  let F : ℝ → E4 := fun ε => stereo (curveM Q ε)
  have hF0 : F ε0 = toE4 y := by
    show stereo (curveM Q ε0) = toE4 y
    unfold curveM
    rw [← hQ]
    exact stereo_Sinv _
  have hcont : ContinuousAt F ε0 := by
    have hc : mtr (mmul (curveM Q ε0) pole) ≠ 1 :=
      ne_of_lt (mtr_pole_lt_of_mdet_ne (onS4_curveM Q (sq_lt_one_of hε00 hε01))
        (ne_of_gt (mdet_curveM Q (sq_lt_one_of hε00 hε01))))
    exact (continuousAt_stereo hc).comp (continuous_curveM Q).continuousAt
  let G : ℝ → ↥Yset := curvePt Q (show ↥Yset from y)
  have hev : ∀ᶠ ε in 𝓝[>] ε0, ε ∈ Set.Ioo ε0 1 := Ioo_mem_nhdsGT hε01
  have hGF : ∀ ε ∈ Set.Ioo ε0 1, (G ε : E4) = F ε := by
    intro ε hε
    exact curvePt_val Q _ ⟨le_trans hε00 hε.1.le, hε.2⟩
  have hT : Tendsto G (𝓝[>] ε0) (𝓝 (show ↥Yset from y)) := by
    rw [tendsto_subtype_rng]
    have h1 : Tendsto F (𝓝[>] ε0) (𝓝 (toE4 y)) := by
      rw [← hF0]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [hev] with ε hε
    exact (hGF ε hε).symm
  refine mem_closure_of_tendsto (f := fun ε => (show AHY from G ε)) hT ?_
  filter_upwards [hev] with ε hε
  have h2 : r (show AHY from G ε) = rOfMu (muOfS (Sinv (F ε))) := by
    rw [hr (show AHY from G ε)]
    have h : toE4 (show AHY from G ε) = F ε := hGF ε hε
    rw [h]
  show Real.pi < r (show AHY from G ε)
  rw [h2]
  exact rOfMu_curveM Q (lt_of_le_of_lt hε00 hε.1) hε.2

end EinsteinSmallDiameter.AHBuild.FieldsP7Aux1
