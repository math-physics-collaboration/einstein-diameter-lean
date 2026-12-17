import EinsteinSmallDiameter.Existence.BlowupCoreSplit4
import EinsteinSmallDiameter.Existence.PairChartDefs

/-!
# Helpers of `BlowupPairCore.lean` (4): continuity of `𝔻̂` in the 1-jet at a point
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set
namespace EinsteinSmallDiameter
namespace Existence
open Models Construction
variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}
local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem cpcA_tendsto_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℕ → E7 →L[ℝ] F}
    {g : E7 →L[ℝ] F} (h : ∀ e > 0, ∀ᶠ n in atTop, ‖f n - g‖ ≤ e) : Tendsto f atTop (𝓝 g) := by
  have key : Tendsto (fun n => ‖f n - g‖) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · exact Eventually.of_forall fun n => lt_of_lt_of_le ha (ContinuousLinearMap.opNorm_nonneg _)
    · exact (h (a / 2) (half_pos ha)).mono fun n hn => by linarith
  exact (tendsto_iff_norm_sub_tendsto_zero).2 key

theorem cpcA_symDH_cont (j : Fin 7) {w0 : Alt 3} (h : IsPositive w0) (x0 : Alt 1 × Alt 0) :
    ContinuousAt (fun p : Alt 3 × (Alt 1 × Alt 0) => symDH p.1 j p.2) (w0, x0) := by
  obtain ⟨symA, symB, hA, hB, hAs, hBs⟩ := pcs_symbols
  have h1 : ContinuousAt (fun w => symA w j) w0 :=
    ((hAs j).continuousOn).continuousAt (isOpen_setOf_isPositive.mem_nhds h)
  have h2 : ContinuousAt (fun p : Alt 3 × (Alt 1 × Alt 0) => symA p.1 j) (w0, x0) :=
    h1.comp_of_eq (f := Prod.fst) continuousAt_fst rfl
  have hc : ContinuousAt (fun p : Alt 3 × (Alt 1 × Alt 0) =>
      pcCoord.symm (symA p.1 j (pcCoord p.2))) (w0, x0) :=
    pcCoord.symm.continuous.continuousAt.comp
      (h2.clm_apply (pcCoord.continuous.continuousAt.comp continuousAt_snd))
  refine hc.congr ?_
  filter_upwards [(isOpen_setOf_isPositive.preimage continuous_fst).mem_nhds
    (show (w0, x0) ∈ {p : Alt 3 × (Alt 1 × Alt 0) | IsPositive p.1} from h)] with p hp
  have hp' : IsPositive p.1 := hp
  rw [hA p.1 hp' j p.2]
  simp

theorem cpcA_symBDH_cont {w0 : Alt 3} (h : IsPositive w0) (L0 : E7 →L[ℝ] Alt 3)
    (x0 : Alt 1 × Alt 0) :
    ContinuousAt (fun p : Alt 3 × (E7 →L[ℝ] Alt 3) × (Alt 1 × Alt 0) => symBDH p.1 p.2.1 p.2.2)
      (w0, L0, x0) := by
  obtain ⟨symA, symB, hA, hB, hAs, hBs⟩ := pcs_symbols
  have hmem : {q : Alt 3 × (E7 →L[ℝ] Alt 3) | IsPositive q.1} ∈ 𝓝 (w0, L0) :=
    (isOpen_setOf_isPositive.preimage continuous_fst).mem_nhds
      (show (w0, L0) ∈ {q : Alt 3 × (E7 →L[ℝ] Alt 3) | IsPositive q.1} from h)
  have h1 : ContinuousAt (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => symB q.1 q.2) (w0, L0) :=
    ((hBs.continuousOn).continuousAt (by
      have : {w | IsPositive w} ×ˢ (univ : Set (E7 →L[ℝ] Alt 3)) =
          {q : Alt 3 × (E7 →L[ℝ] Alt 3) | IsPositive q.1} := by ext q; simp
      rw [this]; exact hmem))
  have h2 : ContinuousAt (fun p : Alt 3 × (E7 →L[ℝ] Alt 3) × (Alt 1 × Alt 0) => symB p.1 p.2.1)
      (w0, L0, x0) :=
    h1.comp_of_eq (f := fun p : Alt 3 × (E7 →L[ℝ] Alt 3) × (Alt 1 × Alt 0) => (p.1, p.2.1))
      (continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)) rfl
  have hc : ContinuousAt (fun p : Alt 3 × (E7 →L[ℝ] Alt 3) × (Alt 1 × Alt 0) =>
      pcCoord.symm (symB p.1 p.2.1 (pcCoord p.2.2))) (w0, L0, x0) :=
    pcCoord.symm.continuous.continuousAt.comp
      (h2.clm_apply (pcCoord.continuous.continuousAt.comp (continuousAt_snd.comp continuousAt_snd)))
  refine hc.congr ?_
  filter_upwards [(isOpen_setOf_isPositive.preimage continuous_fst).mem_nhds
    (show (w0, L0, x0) ∈ {p : Alt 3 × (E7 →L[ℝ] Alt 3) × (Alt 1 × Alt 0) | IsPositive p.1} from h)]
    with p hp
  have hp' : IsPositive p.1 := hp
  rw [hB p.1 hp' p.2.1 p.2.2]
  simp

theorem cpcA_tendsto_symDH (j : Fin 7) {w : ℕ → Alt 3} {w0 : Alt 3} (h : IsPositive w0)
    {a : ℕ → Alt 1 × Alt 0} {a0 : Alt 1 × Alt 0} (hw : Tendsto w atTop (𝓝 w0))
    (ha : Tendsto a atTop (𝓝 a0)) :
    Tendsto (fun n => symDH (w n) j (a n)) atTop (𝓝 (symDH w0 j a0)) :=
  by simpa only [Function.comp_def] using (cpcA_symDH_cont j h a0).tendsto.comp (hw.prodMk_nhds ha)

theorem cpcA_tendsto_symBDH {w : ℕ → Alt 3} {w0 : Alt 3} (h : IsPositive w0)
    {L : ℕ → E7 →L[ℝ] Alt 3} {L0 : E7 →L[ℝ] Alt 3} {a : ℕ → Alt 1 × Alt 0} {a0 : Alt 1 × Alt 0}
    (hw : Tendsto w atTop (𝓝 w0)) (hL : Tendsto L atTop (𝓝 L0)) (ha : Tendsto a atTop (𝓝 a0)) :
    Tendsto (fun n => symBDH (w n) (L n) (a n)) atTop (𝓝 (symBDH w0 L0 a0)) :=
  by simpa only [Function.comp_def] using
    (cpcA_symBDH_cont h L0 a0).tendsto.comp (hw.prodMk_nhds (hL.prodMk_nhds ha))

set_option maxHeartbeats 800000 in
theorem cpcA_dh_jet (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (v : TauCeti.RoughForm 𝓘₇ E7 ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ E7 ℝ 0)
    (hbg : ContDiff ℝ 2 (fun p : E7 => atPoint (k := 3) bg p))
    (hpos : IsPositive (atPoint (k := 3) bg 0))
    (hv : ContDiff ℝ 1 (fun p : E7 => atPoint (k := 1) v p))
    (hf : ContDiff ℝ 1 (fun p : E7 => atPoint (k := 0) f p)) :
    dhatComp bg v f 0 =
      ∑ j, symDH (atPoint (k := 3) bg 0) j
          (fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) 0 (EuclideanSpace.single j 1),
            fderiv ℝ (fun q : E7 => atPoint (k := 0) f q) 0 (EuclideanSpace.single j 1)) +
        symBDH (atPoint (k := 3) bg 0) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) 0)
          (atPoint (k := 1) v 0, atPoint (k := 0) f 0) := by
  have hU : IsOpen {p : E7 | IsPositive (atPoint (k := 3) bg p)} :=
    isOpen_setOf_isPositive.preimage hbg.continuous
  exact pcs_jet hU bg v f hbg.contDiffOn (fun p hp => hp) hv.contDiffOn hf.contDiffOn
    (p := 0) hpos

set_option maxHeartbeats 800000 in
theorem cpcA_dh_tendsto {bgn : ℕ → TauCeti.RoughForm 𝓘₇ E7 ℝ 3} {bg0 : TauCeti.RoughForm 𝓘₇ E7 ℝ 3}
    {vn : ℕ → TauCeti.RoughForm 𝓘₇ E7 ℝ 1} {v0 : TauCeti.RoughForm 𝓘₇ E7 ℝ 1}
    {fn : ℕ → TauCeti.RoughForm 𝓘₇ E7 ℝ 0} {f0 : TauCeti.RoughForm 𝓘₇ E7 ℝ 0}
    (hbg0 : ContDiff ℝ 2 (fun p : E7 => atPoint (k := 3) bg0 p))
    (hpos0 : IsPositive (atPoint (k := 3) bg0 0))
    (hv0 : ContDiff ℝ 1 (fun p : E7 => atPoint (k := 1) v0 p))
    (hf0 : ContDiff ℝ 1 (fun p : E7 => atPoint (k := 0) f0 p))
    (hbgn : ∀ᶠ n in atTop, ContDiff ℝ 2 (fun p : E7 => atPoint (k := 3) (bgn n) p))
    (hvn : ∀ᶠ n in atTop, ContDiff ℝ 1 (fun p : E7 => atPoint (k := 1) (vn n) p))
    (hfn : ∀ᶠ n in atTop, ContDiff ℝ 1 (fun p : E7 => atPoint (k := 0) (fn n) p))
    (b1 : Tendsto (fun n => atPoint (k := 3) (bgn n) 0) atTop (𝓝 (atPoint (k := 3) bg0 0)))
    (b2 : Tendsto (fun n => fderiv ℝ (fun p : E7 => atPoint (k := 3) (bgn n) p) 0) atTop
      (𝓝 (fderiv ℝ (fun p : E7 => atPoint (k := 3) bg0 p) 0)))
    (c1 : Tendsto (fun n => atPoint (k := 1) (vn n) 0) atTop (𝓝 (atPoint (k := 1) v0 0)))
    (c2 : Tendsto (fun n => fderiv ℝ (fun p : E7 => atPoint (k := 1) (vn n) p) 0) atTop
      (𝓝 (fderiv ℝ (fun p : E7 => atPoint (k := 1) v0 p) 0)))
    (d1 : Tendsto (fun n => atPoint (k := 0) (fn n) 0) atTop (𝓝 (atPoint (k := 0) f0 0)))
    (d2 : Tendsto (fun n => fderiv ℝ (fun p : E7 => atPoint (k := 0) (fn n) p) 0) atTop
      (𝓝 (fderiv ℝ (fun p : E7 => atPoint (k := 0) f0 p) 0))) :
    Tendsto (fun n => dhatComp (bgn n) (vn n) (fn n) 0) atTop (𝓝 (dhatComp bg0 v0 f0 0)) := by
  have hposn : ∀ᶠ n in atTop, IsPositive (atPoint (k := 3) (bgn n) 0) :=
    b1.eventually (isOpen_setOf_isPositive.mem_nhds hpos0)
  rw [cpcA_dh_jet bg0 v0 f0 hbg0 hpos0 hv0 hf0]
  have hlim : Tendsto (fun n => ∑ j, symDH (atPoint (k := 3) (bgn n) 0) j
        (fderiv ℝ (fun q : E7 => atPoint (k := 1) (vn n) q) 0 (EuclideanSpace.single j 1),
          fderiv ℝ (fun q : E7 => atPoint (k := 0) (fn n) q) 0 (EuclideanSpace.single j 1)) +
        symBDH (atPoint (k := 3) (bgn n) 0) (fderiv ℝ (fun q : E7 => atPoint (k := 3) (bgn n) q) 0)
          (atPoint (k := 1) (vn n) 0, atPoint (k := 0) (fn n) 0)) atTop
      (𝓝 (∑ j, symDH (atPoint (k := 3) bg0 0) j
        (fderiv ℝ (fun q : E7 => atPoint (k := 1) v0 q) 0 (EuclideanSpace.single j 1),
          fderiv ℝ (fun q : E7 => atPoint (k := 0) f0 q) 0 (EuclideanSpace.single j 1)) +
        symBDH (atPoint (k := 3) bg0 0) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg0 q) 0)
          (atPoint (k := 1) v0 0, atPoint (k := 0) f0 0))) := by
    refine Tendsto.add (tendsto_finsetSum _ fun j _ => ?_) ?_
    · exact cpcA_tendsto_symDH j hpos0 b1 (Tendsto.prodMk_nhds
        (((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single j (1 : ℝ))).continuous.tendsto _).comp c2)
        (((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single j (1 : ℝ))).continuous.tendsto _).comp d2))
    · exact cpcA_tendsto_symBDH hpos0 b1 b2 (c1.prodMk_nhds d1)
  refine hlim.congr' ?_
  filter_upwards [hposn, hbgn, hvn, hfn] with n h1 h2 h3 h4
  exact (cpcA_dh_jet _ _ _ h2 h1 h3 h4).symm

end Existence
end EinsteinSmallDiameter
