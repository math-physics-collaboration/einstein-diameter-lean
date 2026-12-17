import EinsteinSmallDiameter.AHClassical.TransferE3Aux1
import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Lemma E3, part 2: the orientation sign of the frame `frameY` is constant

For an orientation `o` of `Y` and `z` principal, `vol_o(frameY Q z) = ±1` (`frameY` orthonormal, lemma
E2, taken as a hypothesis), and whether it is `+1` does not depend on `z`:
* `param` preserves or reverses orientation (from a fixed orientation of the model space `ℂ²`)
  uniformly on the preconnected set `{|z|² > π}` (`IsPreconnected.isOrientationPreservingAt_iff`);
* the frame `fT · z` of `ℂ²` has a constant orientation: its determinant in the basis `fT · z₀` is
  continuous and nonzero on the preconnected set, and `1` at `z₀`.
With the definition of `orient`, this gives `vol_{orient Q}(frameY Q z) = −1` (lemma E3).
-/

open scoped ContDiff Manifold
open Bundle Module

namespace EinsteinSmallDiameter.AHClassical.TransferE3Aux2

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel TransferE3Aux1

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Q : AtiyahHitchinClassical)

/-- The statement of lemma E2 (`TransferLeaves.frame_inner`), used as a hypothesis. -/
def FrameInner : Prop :=
  ∀ {z : C2}, Real.pi < sqNorm z → ∀ a b : Fin 4,
    @inner ℝ (TangentSpace 𝓘₄ (Q.param z)) _ (frameY Q z a) (frameY Q z b) = if a = b then 1 else 0

variable {Q}

theorem z0_mem : z0 ∈ U := by
  show Real.pi < sqNorm z0
  have : sqNorm z0 = 4 := by norm_num [z0, sqNorm, Complex.normSq_apply]
  rw [this]; exact Real.pi_lt_four

theorem frameY_orthonormal (hE2 : FrameInner Q) {z : C2} (hz : z ∈ U) :
    Orthonormal ℝ (frameY Q z) :=
  orthonormal_iff_ite.2 (hE2 hz)

theorem cardY (y : Q.Y) : Fintype.card (Fin 4) = finrank ℝ (TangentSpace 𝓘₄ y) :=
  (Q.orientation.finrank_tangentSpace_eq y).symm

/-- The orthonormal basis `frameY Q z` of `T_{param z} Y`. -/
noncomputable def bY (hE2 : FrameInner Q) {z : C2} (hz : z ∈ U) :
    Basis (Fin 4) ℝ (TangentSpace 𝓘₄ (Q.param z)) :=
  basisOfOrthonormalOfCardEqFinrank (frameY_orthonormal hE2 hz) (cardY (Q.param z))

theorem coe_bY (hE2 : FrameInner Q) {z : C2} (hz : z ∈ U) : (bY hE2 hz : Fin 4 → _) = frameY Q z :=
  coe_basisOfOrthonormalOfCardEqFinrank _ _

theorem fT_linearIndependent (hE2 : FrameInner Q) {z : C2} (hz : z ∈ U) :
    LinearIndependent ℝ (fun a ↦ fT a z) :=
  LinearIndependent.of_comp (mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z).toLinearMap
    (frameY_orthonormal hE2 hz).linearIndependent

theorem cardC (z : C2) : Fintype.card (Fin 4) = finrank ℝ C2 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex]
  rfl

/-- The basis `fT · z` of `ℂ²`. -/
noncomputable def bC (hE2 : FrameInner Q) {z : C2} (hz : z ∈ U) : Basis (Fin 4) ℝ C2 :=
  basisOfLinearIndependentOfCardEqFinrank (fT_linearIndependent hE2 hz) (cardC z)

theorem coe_bC (hE2 : FrameInner Q) {z : C2} (hz : z ∈ U) :
    (bC hE2 hz : Fin 4 → C2) = fun a ↦ fT a z :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- The determinant of `fT · z` in the basis `fT · z₀` is positive on the principal set. -/
theorem det_pos (hE2 : FrameInner Q) {z : C2} (hz : z ∈ U) :
    0 < (bC hE2 z0_mem).det (fun a ↦ fT a z) := by
  set e : Basis (Fin 4) ℝ C2 := bC hE2 z0_mem with he
  let d : C2 → ℝ := fun w ↦ e.det (fun a ↦ fT a w)
  have hcont : ContinuousOn d U := by
    intro w hw
    apply ContinuousAt.continuousWithinAt
    have hd : d = fun w ↦ (Matrix.of fun i j ↦ e.coord i (fT j w)).det := by
      funext w; simp only [d, Basis.det_apply, Basis.coord_apply]; rfl
    rw [hd]
    refine (continuous_id.matrix_det).continuousAt.comp (f := fun w ↦ Matrix.of fun i j ↦
      e.coord i (fT j w)) ?_
    refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_
    exact (LinearMap.continuous_of_finiteDimensional (e.coord i)).continuousAt.comp
      (continuousAt_fT hw j)
  have hne : ∀ w (hw : w ∈ U), d w ≠ 0 := by
    intro w hw
    have h := (e.isUnit_det (bC hE2 hw)).ne_zero
    rw [coe_bC] at h
    exact h
  have h0 : d z0 = 1 := by
    have := e.det_self
    rw [he, coe_bC] at this
    exact this
  by_contra hneg
  push Not at hneg
  have := U_isPreconnected.intermediate_value hz z0_mem hcont ⟨hneg, by rw [h0]; exact zero_le_one⟩
  obtain ⟨w, hw, hw0⟩ := this
  exact hne w hw hw0

/-- The basis `fT · z` has the orientation of `fT · z₀`. -/
theorem bC_orientation (hE2 : FrameInner Q) {z : C2} (hz : z ∈ U) :
    (bC hE2 hz).orientation = (bC hE2 z0_mem).orientation := by
  refine ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
  rw [coe_bC]
  exact det_pos hE2 hz

/-! ### The orientation of `frameY` -/

open TauCeti.Manifold.Orientation in
/-- A fixed orientation of the model space `ℂ²`. -/
noncomputable def oC (hE2 : FrameInner Q) : TauCeti.Manifold.Orientation 𝓘(ℝ, C2) C2 (Fin 4) :=
  TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, C2)) (bC hE2 z0_mem).orientation (cardC z0)

theorem param_contMDiffAt {z : C2} (hz : z ∈ U) : ContMDiffAt 𝓘(ℝ, C2) 𝓘₄ 1 Q.param z :=
  (Q.param_smooth.contMDiffAt (U_isOpen.mem_nhds hz)).of_le (by simp)

theorem mfderiv_bC (hE2 : FrameInner Q) {z : C2} (hz : z ∈ U) (i : Fin 4) :
    mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z ((bC hE2 hz : Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, C2) z)) i) =
      bY hE2 hz i := by
  rw [coe_bY]
  show mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z ((bC hE2 hz : Fin 4 → C2) i) = _
  rw [coe_bC]; rfl

theorem param_isInvertible (hE2 : FrameInner Q) {z : C2} (hz : z ∈ U) :
    (mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z).IsInvertible := by
  obtain ⟨e, he, -⟩ := TauCeti.exists_coe_eq_mfderiv_of_basis
    (bC hE2 hz : Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, C2) z)) (bY hE2 hz) (mfderiv_bC hE2 hz)
  exact ⟨e, he⟩

/-- At a principal point: `frameY` is positive for `o` iff (`param` preserves orientation iff `fT`
is positive for the model orientation). -/
theorem key (hE2 : FrameInner Q) (o : TauCeti.Manifold.Orientation 𝓘₄ Q.Y (Fin 4)) {z : C2}
    (hz : z ∈ U) :
    (bY hE2 hz).orientation = o.orientationAt (Q.param z) ↔
      (TauCeti.Manifold.Orientation.IsOrientationPreservingAt (oC hE2) o Q.param z ↔
        (bC hE2 hz : Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, C2) z)).orientation =
          (oC hE2).orientationAt z) := by
  have h := TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_basis
    (o := oC hE2) (o' := o) (f := Q.param) (x := z)
    (bC hE2 hz : Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, C2) z)) (bY hE2 hz) (mfderiv_bC hE2 hz)
  tauto

/-- The sign of `frameY` for a fixed orientation `o` is the same at all principal points. -/
theorem frame_pos_iff (hE2 : FrameInner Q) (o : TauCeti.Manifold.Orientation 𝓘₄ Q.Y (Fin 4))
    {z : C2} (hz : z ∈ U) :
    (bY hE2 hz).orientation = o.orientationAt (Q.param z) ↔
      (bY hE2 z0_mem).orientation = o.orientationAt (Q.param z0) := by
  rw [key hE2 o hz, key hE2 o z0_mem]
  have hP := IsPreconnected.isOrientationPreservingAt_iff U_isPreconnected
    (fun x hx ↦ param_contMDiffAt hx) (fun x hx ↦ param_isInvertible hE2 hx) (oC hE2) o hz z0_mem
  have hC : (bC hE2 hz : Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, C2) z)).orientation =
        (oC hE2).orientationAt z ↔
      (bC hE2 z0_mem : Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, C2) z0)).orientation =
        (oC hE2).orientationAt z0 := by
    have h1 : (oC hE2).orientationAt z = (oC hE2).orientationAt z0 :=
      TauCeti.Manifold.Orientation.orientationAt_eq_orientationAt _ z z0
    have h2 : (bC hE2 hz).orientation = (bC hE2 z0_mem).orientation := bC_orientation hE2 hz
    constructor
    · intro h; exact h2.symm.trans (h.trans h1)
    · intro h; exact h2.trans (h.trans h1.symm)
  rw [hP, hC]

open Classical in
/-- `vol_o(frameY Q z)` is `1` or `−1` according to the orientation of `frameY`. -/
theorem vol_eq (hE2 : FrameInner Q) (o : TauCeti.Manifold.Orientation 𝓘₄ Q.Y (Fin 4)) {z : C2}
    (hz : z ∈ U) :
    TauCeti.riemannianVolumeForm o (Q.param z) (frameY Q z) =
      if (bY hE2 hz).orientation = o.orientationAt (Q.param z) then 1 else -1 := by
  have horth : Orthonormal ℝ (bY hE2 hz) := by rw [coe_bY]; exact frameY_orthonormal hE2 hz
  split_ifs with h
  · have := TauCeti.riemannianVolumeForm_apply_of_orthonormal o (Q.param z) (bY hE2 hz) h horth
    rwa [coe_bY] at this
  · have := TauCeti.riemannianVolumeForm_apply_orthonormal_of_opposite o (Q.param z)
      ((bY hE2 hz).toOrthonormalBasis horth) (by rwa [Basis.toBasis_toOrthonormalBasis])
    rwa [Basis.coe_toOrthonormalBasis, coe_bY] at this

/-- **Lemma E3** (`TransferLeaves.vol_frame`), from lemma E2. -/
theorem vol_frame' (hE2 : FrameInner Q) {z : C2} (hz : Real.pi < sqNorm z) :
    TauCeti.riemannianVolumeForm (orient Q) (Q.param z) (frameY Q z) = -1 := by
  have hzU : z ∈ U := hz
  -- at `z₀` the frame is negatively oriented for `orient Q`
  have hneg0 : ¬ (bY hE2 z0_mem).orientation = (orient Q).orientationAt (Q.param z0) := by
    intro hpos
    have h1 := vol_eq hE2 (orient Q) z0_mem
    rw [if_pos hpos] at h1
    have hQ := vol_eq hE2 Q.orientation z0_mem
    unfold orient at h1
    split_ifs at h1 with hlt
    · rw [h1] at hlt; norm_num at hlt
    · rw [TauCeti.riemannianVolumeForm_neg] at h1
      change -(TauCeti.riemannianVolumeForm Q.orientation (Q.param z0) (frameY Q z0)) = 1 at h1
      rw [hQ] at h1 hlt
      split_ifs at h1 hlt
      · norm_num at h1
      · exact hlt (by norm_num)
  rw [vol_eq hE2 (orient Q) hzU, if_neg (fun h ↦ hneg0 ((frame_pos_iff hE2 (orient Q) hzU).1 h))]

end EinsteinSmallDiameter.AHClassical.TransferE3Aux2
