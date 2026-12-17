import EinsteinSmallDiameter.Approx.VolumeCoreAux8

/-! Helpers for `VolumeCore` (V4): chart pieces of `Y` and the iterated integral over `A × T`. -/

open MeasureTheory Set Filter Bundle
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Existence.CoreFrame Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

local instance vcaMeasE4' : MeasurableSpace E4 := inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin 4)))
local instance vcaBorelE4' : BorelSpace E4 := inferInstanceAs (BorelSpace (EuclideanSpace ℝ (Fin 4)))

theorem vcaB4_addHaar : vcaB4.addHaar = (volume : Measure E4) :=
  OrthonormalBasis.addHaar_eq_volume (EuclideanSpace.basisFun (Fin 4) ℝ : OrthonormalBasis (Fin 4) ℝ E4)

/-- Change of variables for a chart piece: `∫_T J(κ) = vol_Y(κ '' T)`. -/
theorem vca_chart_vol (AH : AtiyahHitchinData) (κ : E4 → AH.Y) (T : Set E4) (hT : MeasurableSet T)
    (hinj : InjOn κ T) (hmd : ∀ z ∈ T, MDifferentiableAt 𝓘₄ 𝓘₄ κ z) :
    ∫⁻ z in T, ENNReal.ofReal (TauCeti.riemannianJacobian (I := 𝓘₄) vcaB4 κ z) =
      TauCeti.riemannianVolume 𝓘₄ AH.Y (κ '' T) := by
  have h := vcaB4.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓘₄) (M := AH.Y) rfl hT hinj hmd 1
  rw [vcaB4_addHaar] at h
  simp only [Pi.one_apply, mul_one, lintegral_const, one_mul, Measure.restrict_apply_univ] at h
  exact h.symm


theorem vcaΨe_coe : (⇑vcaΨe : E7 → E3 × E4) = vcaΨ := funext vcaΨe_apply

/-- The `n`-th piece: for a measurable `d ⊆ source` of the chart at `c`, the set of chart coordinates `T`. -/
theorem vca_piece_vol (P : Params) (Y : CoreY) (c : Y.ah.Y) (d B : Set Y.ah.Y) (hd : MeasurableSet d)
    (hdsub : d ⊆ (extChartAt 𝓘₄ c).source) (hB : MeasurableSet B) (A : Set E3) (hA : MeasurableSet A)
    (q0 : CoreCover P Y.ah) :
    let R : Set Y.ah.Y := {y | P.gs * Y.ah.r y < P.r1}
    let κ : E4 → Y.ah.Y := (extChartAt 𝓘₄ c).symm
    let T : Set E4 := (extChartAt 𝓘₄ c).target ∩ κ ⁻¹' (d ∩ B ∩ R)
    MeasurableSet T ∧ κ '' T = d ∩ B ∩ R := by
  intro R κ T
  have hRo : IsOpen R := isOpen_lt (continuous_const.mul Y.ah.r_continuous) continuous_const
  have hcont : ContinuousOn κ (extChartAt 𝓘₄ c).target := continuousOn_extChartAt_symm c
  refine ⟨?_, ?_⟩
  · have := hcont.measurableSet_preimage_inter (isOpen_extChartAt_target c).measurableSet
      ((hd.inter hB).inter hRo.measurableSet)
    rwa [inter_comm] at this
  · ext y
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact hz2
    · intro hy
      refine ⟨extChartAt 𝓘₄ c y, ⟨(extChartAt 𝓘₄ c).map_source (hdsub hy.1.1), ?_⟩, ?_⟩
      · show κ (extChartAt 𝓘₄ c y) ∈ d ∩ B ∩ R
        rw [show κ (extChartAt 𝓘₄ c y) = y from (extChartAt 𝓘₄ c).left_inv (hdsub hy.1.1)]
        exact hy
      · exact (extChartAt 𝓘₄ c).left_inv (hdsub hy.1.1)


theorem vca_cover_generic (P : Params) (AH : AtiyahHitchinData) (Y : CoreY) (hY : Y.ah = AH)
    (hne : ∃ y : AH.Y, P.gs * AH.r y < P.r1) (A : Set E3) (hA : MeasurableSet A) (B : Set AH.Y)
    (hB : MeasurableSet B) :
    ∃ (f : ℕ → E7 → CoreCover P AH) (S : ℕ → Set E7),
      (∀ n, MeasurableSet (S n)) ∧
      {q : CoreCover P AH | q.1.1 ∈ A ∧ q.1.2 ∈ B} ⊆ ⋃ n, f n '' S n ∧
      (∀ n, ∀ x ∈ S n, (f n x).1.1 ∈ A ∧ (f n x).1.2 ∈ B ∧ ContMDiffAt 𝓘₇ 𝓘₇ ∞ (f n) x ∧
        ∃ V ∈ 𝓝 x, InjOn (f n) V) ∧
      (∑' n, ∫⁻ x in S n, ENNReal.ofReal (Real.sqrt (Matrix.of fun i j : Fin 7 ↦
          Assembly.formInner (atPoint (phiProd P AH) (f n x))
            (mfderiv 𝓘₇ 𝓘₇ (f n) x (E7.e i)) (mfderiv 𝓘₇ 𝓘₇ (f n) x (E7.e j))).det)) ≤
        ENNReal.ofReal (P.LT * P.L2 * P.L3 * P.gs ^ 4) * volume A *
          TauCeti.riemannianVolume 𝓘₄ AH.Y B := by
  subst hY
  classical
  obtain ⟨y1, hy1⟩ := hne
  let q0 : CoreCover P Y.ah := ⟨(0, y1), hy1⟩
  let R : Set Y.ah.Y := {y | P.gs * Y.ah.r y < P.r1}
  obtain ⟨d, hd, hdisj, hcov, hsub⟩ := TauCeti.exists_disjoint_measurableSet_cover_of_mem_nhds
    (S := (univ : Set Y.ah.Y)) ⟨y1, mem_univ _⟩ (fun y => (extChartAt 𝓘₄ y).source)
    (fun y _ => extChartAt_source_mem_nhds y) (fun y _ => (isOpen_extChartAt_source y).measurableSet)
  choose c _ hcsub using hsub
  let κ : ℕ → E4 → Y.ah.Y := fun n => (extChartAt 𝓘₄ (c n)).symm
  let T : ℕ → Set E4 := fun n => (extChartAt 𝓘₄ (c n)).target ∩ κ n ⁻¹' (d n ∩ B ∩ R)
  have hpiece := fun n => vca_piece_vol P Y (c n) (d n) B (hd n) (hcsub n) hB A hA q0
  have hTm : ∀ n, MeasurableSet (T n) := fun n => (hpiece n).1
  have hTim : ∀ n, κ n '' T n = d n ∩ B ∩ R := fun n => (hpiece n).2
  have hκs : ∀ n, ∀ z ∈ (extChartAt 𝓘₄ (c n)).target, ContMDiffAt 𝓘₄ 𝓘₄ ∞ (κ n) z := fun n z hz =>
    (contMDiffOn_extChartAt_symm (c n)).contMDiffAt ((isOpen_extChartAt_target (c n)).mem_nhds hz)
  have hvalid : ∀ n, ∀ x ∈ vcaΨ ⁻¹' (A ×ˢ T n), tProj x ∈ A ∧ wProj x ∈ (extChartAt 𝓘₄ (c n)).target ∧
      κ n (wProj x) ∈ d n ∧ κ n (wProj x) ∈ B ∧ P.gs * Y.ah.r (κ n (wProj x)) < P.r1 := by
    intro n x hx
    obtain ⟨hxA, hxT⟩ : tProj x ∈ A ∧ wProj x ∈ T n := hx
    exact ⟨hxA, hxT.1, hxT.2.1.1, hxT.2.1.2, hxT.2.2⟩
  refine ⟨fun n => vcaf P Y.ah (κ n) q0, fun n => vcaΨ ⁻¹' (A ×ˢ T n), ?_, ?_, ?_, ?_⟩
  · intro n
    rw [← vcaΨe_coe]
    exact vcaΨe.measurable (hA.prod (hTm n))
  · intro q hq
    obtain ⟨hqA, hqB⟩ := hq
    have hy : q.1.2 ∈ ⋃ n, d n := hcov (mem_univ _)
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    have hsrc := hcsub n hn
    have hz : extChartAt 𝓘₄ (c n) q.1.2 ∈ (extChartAt 𝓘₄ (c n)).target := (extChartAt 𝓘₄ (c n)).map_source hsrc
    have hκz : κ n (extChartAt 𝓘₄ (c n) q.1.2) = q.1.2 := (extChartAt 𝓘₄ (c n)).left_inv hsrc
    have hx : vcaΨ (vcaΨe.symm (q.1.1, extChartAt 𝓘₄ (c n) q.1.2)) = (q.1.1, extChartAt 𝓘₄ (c n) q.1.2) := by
      rw [← vcaΨe_coe]; exact vcaΨe.apply_symm_apply _
    have hxt : tProj (vcaΨe.symm (q.1.1, extChartAt 𝓘₄ (c n) q.1.2)) = q.1.1 := congrArg Prod.fst hx
    have hxw : wProj (vcaΨe.symm (q.1.1, extChartAt 𝓘₄ (c n) q.1.2)) = extChartAt 𝓘₄ (c n) q.1.2 :=
      congrArg Prod.snd hx
    refine mem_iUnion.2 ⟨n, vcaΨe.symm (q.1.1, extChartAt 𝓘₄ (c n) q.1.2), ?_, ?_⟩
    · show vcaΨ _ ∈ A ×ˢ T n
      rw [hx]
      refine ⟨hqA, hz, ?_⟩
      show κ n (extChartAt 𝓘₄ (c n) q.1.2) ∈ d n ∩ B ∩ R
      rw [hκz]
      exact ⟨⟨hn, hqB⟩, q.2⟩
    · have hval : P.gs * Y.ah.r (κ n (wProj (vcaΨe.symm (q.1.1, extChartAt 𝓘₄ (c n) q.1.2)))) < P.r1 := by
        rw [hxw, hκz]; exact q.2
      apply Subtype.ext
      rw [vcaf_val P Y.ah (κ n) q0 _ hval]
      simp only [rawChart, hxt, hxw, hκz, zero_add]
  · intro n x hx
    obtain ⟨hxA, hxt, hxd, hxB, hxR⟩ := hvalid n x hx
    have hcv := vcaf_val P Y.ah (κ n) q0 x hxR
    have hκx := hκs n _ hxt
    refine ⟨?_, ?_, vcaf_contMDiffAt P Y.ah (κ n) q0 x hκx hxR, ?_⟩
    · show ((vcaf P Y.ah (κ n) q0 x : CoreCover P Y.ah) : E3 × Y.ah.Y).1 ∈ A
      rw [hcv]; simpa [rawChart] using hxA
    · show ((vcaf P Y.ah (κ n) q0 x : CoreCover P Y.ah) : E3 × Y.ah.Y).2 ∈ B
      rw [hcv]; exact hxB
    · have hc1 : ContinuousAt wProj x := wProj.continuous.continuousAt
      have h1 : ∀ᶠ y in 𝓝 x, wProj y ∈ (extChartAt 𝓘₄ (c n)).target :=
        hc1.eventually ((isOpen_extChartAt_target (c n)).mem_nhds hxt)
      have h2 : ∀ᶠ y in 𝓝 x, P.gs * Y.ah.r (κ n (wProj y)) < P.r1 := by
        have hc : ContinuousAt (fun y : E7 => P.gs * Y.ah.r (κ n (wProj y))) x :=
          continuousAt_const.mul (Y.ah.r_continuous.continuousAt.comp (hκx.continuousAt.comp hc1))
        exact hc.eventually (gt_mem_nhds hxR)
      refine ⟨{y | wProj y ∈ (extChartAt 𝓘₄ (c n)).target ∧ P.gs * Y.ah.r (κ n (wProj y)) < P.r1},
        h1.and h2, ?_⟩
      intro y1 hy1 y2 hy2 hy
      have e1 := vcaf_val P Y.ah (κ n) q0 y1 hy1.2
      have e2 := vcaf_val P Y.ah (κ n) q0 y2 hy2.2
      have hE : ((vcaf P Y.ah (κ n) q0 y1 : CoreCover P Y.ah) : E3 × Y.ah.Y) =
          ((vcaf P Y.ah (κ n) q0 y2 : CoreCover P Y.ah) : E3 × Y.ah.Y) := congrArg Subtype.val hy
      rw [e1, e2] at hE
      obtain ⟨hE1, hE2⟩ := Prod.mk.inj hE
      have hw : wProj y1 = wProj y2 :=
        (extChartAt 𝓘₄ (c n)).symm.injOn hy1.1 hy2.1 hE2
      have hΨ : vcaΨ y1 = vcaΨ y2 := Prod.ext (by simpa [vcaΨ] using hE1) hw
      rw [← vcaΨe_coe] at hΨ
      exact vcaΨe.injective hΨ
  · set c0 : ℝ := P.LT * P.L2 * P.L3 * P.gs ^ 4 with hc0
    have hc0nn : 0 ≤ c0 := by
      have := P.LT_pos; have := P.L2_pos; have := P.L3_pos; have := P.gs_pos; positivity
    have hstep : ∀ n, ∫⁻ x in vcaΨ ⁻¹' (A ×ˢ T n), ENNReal.ofReal (Real.sqrt (Matrix.of fun i j : Fin 7 ↦
          Assembly.formInner (atPoint (phiProd P Y.ah) (vcaf P Y.ah (κ n) q0 x))
            (mfderiv 𝓘₇ 𝓘₇ (vcaf P Y.ah (κ n) q0) x (E7.e i))
            (mfderiv 𝓘₇ 𝓘₇ (vcaf P Y.ah (κ n) q0) x (E7.e j))).det) =
        ENNReal.ofReal c0 * volume A * TauCeti.riemannianVolume 𝓘₄ Y.ah.Y (d n ∩ B ∩ R) := by
      intro n
      set G : E3 × E4 → ℝ≥0∞ := fun p => ENNReal.ofReal (c0 * TauCeti.riemannianJacobian (I := 𝓘₄) vcaB4 (κ n) p.2)
        with hG
      have hSm : MeasurableSet (vcaΨ ⁻¹' (A ×ˢ T n)) := by
        rw [← vcaΨe_coe]; exact vcaΨe.measurable (hA.prod (hTm n))
      have h1 : ∫⁻ x in vcaΨ ⁻¹' (A ×ˢ T n), ENNReal.ofReal (Real.sqrt (Matrix.of fun i j : Fin 7 ↦
          Assembly.formInner (atPoint (phiProd P Y.ah) (vcaf P Y.ah (κ n) q0 x))
            (mfderiv 𝓘₇ 𝓘₇ (vcaf P Y.ah (κ n) q0) x (E7.e i))
            (mfderiv 𝓘₇ 𝓘₇ (vcaf P Y.ah (κ n) q0) x (E7.e j))).det) =
          ∫⁻ x in vcaΨ ⁻¹' (A ×ˢ T n), G (vcaΨ x) := by
        refine setLIntegral_congr_fun hSm (fun x hx => ?_)
        obtain ⟨hxA, hxt, hxd, hxB, hxR⟩ := hvalid n x hx
        rw [vca_jac_eq P Y q0 (κ n) x (hκs n _ hxt) hxR]
        rfl
      have h2 : ∫⁻ x in vcaΨ ⁻¹' (A ×ˢ T n), G (vcaΨ x) = ∫⁻ p in A ×ˢ T n, G p ∂(volume.prod volume) := by
        have := vcaΨe_mp.setLIntegral_comp_preimage_emb vcaΨe.measurableEmbedding G (A ×ˢ T n)
        rw [vcaΨe_coe] at this
        exact this
      have hTc : ∀ z ∈ T n, ContinuousAt (κ n) z := fun z hz => (hκs n z hz.1).continuousAt
      have hJm : AEMeasurable (TauCeti.riemannianJacobian (I := 𝓘₄) vcaB4 (κ n)) (volume.restrict (T n)) := by
        rw [← vcaB4_addHaar]
        exact vcaB4.aemeasurable_riemannianJacobian (hTm n) hTc
      have hGm : AEMeasurable G ((volume.prod volume : Measure (E3 × E4)).restrict (A ×ˢ T n)) := by
        rw [← Measure.prod_restrict]
        have hg : AEMeasurable (fun z : E4 => ENNReal.ofReal (c0 * TauCeti.riemannianJacobian (I := 𝓘₄) vcaB4 (κ n) z))
            (volume.restrict (T n)) :=
          (hJm.const_mul c0).ennreal_ofReal
        exact hg.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd)
      have h3 : ∫⁻ p in A ×ˢ T n, G p ∂(volume.prod volume) =
          ∫⁻ a in A, ∫⁻ z in T n, G (a, z) := setLIntegral_prod G hGm
      have hinner : ∫⁻ z in T n, ENNReal.ofReal (c0 * TauCeti.riemannianJacobian (I := 𝓘₄) vcaB4 (κ n) z) =
          ENNReal.ofReal c0 * TauCeti.riemannianVolume 𝓘₄ Y.ah.Y (d n ∩ B ∩ R) := by
        simp_rw [ENNReal.ofReal_mul hc0nn]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hTim n]
        congr 1
        refine vca_chart_vol Y.ah (κ n) (T n) (hTm n) ?_ ?_
        · exact (extChartAt 𝓘₄ (c n)).symm.injOn.mono (fun z hz => hz.1)
        · exact fun z hz => (hκs n z hz.1).mdifferentiableAt (by simp)
      rw [h1, h2, h3]
      simp only [hG]
      rw [hinner, setLIntegral_const]
      ring
    simp_rw [hstep]
    rw [ENNReal.tsum_mul_left]
    have hdisj' : Pairwise (Function.onFun Disjoint fun n => d n ∩ B ∩ R) := fun i j hij =>
      (hdisj hij).mono (fun y hy => hy.1.1) (fun y hy => hy.1.1)
    have hmeas' : ∀ n, MeasurableSet (d n ∩ B ∩ R) := fun n =>
      ((hd n).inter hB).inter (isOpen_lt (continuous_const.mul Y.ah.r_continuous) continuous_const).measurableSet
    have hle : ∑' n, TauCeti.riemannianVolume 𝓘₄ Y.ah.Y (d n ∩ B ∩ R) ≤ TauCeti.riemannianVolume 𝓘₄ Y.ah.Y B := by
      rw [← measure_iUnion hdisj' hmeas']
      exact measure_mono (iUnion_subset fun n y hy => hy.1.2)
    gcongr


end Approx
end EinsteinSmallDiameter
