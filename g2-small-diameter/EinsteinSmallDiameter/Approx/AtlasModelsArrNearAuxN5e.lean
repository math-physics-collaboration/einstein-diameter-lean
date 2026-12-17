import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN5a
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesGAux3
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux2
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAux1
import EinsteinSmallDiameter.Approx.VerifyAuxK1

/-!
# `arrN_theta`, part e: moving the nearest plane to the base plane by a lattice translation

* `n5LA γ`: the linear part of the left translation `L_γ` in the coordinates `toE6`; `n5_toE6_mul`,
  `n5_frameVec_mul` (the frame is left-invariant), `n5_mfderiv_L`.
* `n5_FF_eq`: `FF(y) = frameExp(Fval)(y)` at every `y` with `rmin y > R`.
* `n5_FF_transl`: `FF(γ·y) = FF(y)` for `γ ∈ Γ` (`Γ`-invariance of the curvature, `ngC_F_equivariant`, weight `1`).
* `n5_abxBase_mul`: the chart base map commutes with `L_γ` (closed form `abxCFt`).
* `n5_plane_to_base`: every plane is moved to the base plane of its family by some `L_γ`, `γ ∈ Γ`
  (`npd_plane_to_base` with the lattice element exposed).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN5

open Construction Construction.PrequantumCert Existence Nil Curv RminLip BulkTorsion ChartNorm

/-- The linear part of `y ↦ γ·y` in the coordinates `toE6` (`y¹ += γ²y³ + γ⁴y⁵`, `y⁶ += γ²y⁵ + γ³y⁴`). -/
noncomputable def n5LA (γ : H) : E6 →L[ℝ] E6 :=
  ContinuousLinearMap.id ℝ E6 +
    γ.y2 • (EuclideanSpace.proj (2 : Fin 6) : E6 →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 6) (1 : ℝ)) +
    γ.y4 • (EuclideanSpace.proj (4 : Fin 6) : E6 →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 6) (1 : ℝ)) +
    γ.y2 • (EuclideanSpace.proj (4 : Fin 6) : E6 →L[ℝ] ℝ).smulRight (EuclideanSpace.single (5 : Fin 6) (1 : ℝ)) +
    γ.y3 • (EuclideanSpace.proj (3 : Fin 6) : E6 →L[ℝ] ℝ).smulRight (EuclideanSpace.single (5 : Fin 6) (1 : ℝ))

theorem n5LA_apply (γ : H) (v : E6) (i : Fin 6) :
    n5LA γ v i = v i + (if i = 0 then γ.y2 * v 2 + γ.y4 * v 4 else 0) +
      (if i = 5 then γ.y2 * v 4 + γ.y3 * v 3 else 0) := by
  fin_cases i <;> simp [n5LA, PiLp.single_apply] <;> ring

theorem n5_toE6_eq (y : H) : toE6 y = WithLp.toLp 2 ![y.y1, y.y2, y.y3, y.y4, y.y5, y.y6] := rfl
theorem n5_toE6_symm (z : E6) : toE6.symm z = ⟨z 0, z 1, z 2, z 3, z 4, z 5⟩ := rfl

theorem n5_toE6_mul (γ y : H) : toE6 (γ * y) = n5LA γ (toE6 y) + toE6 γ := by
  ext i
  rw [PiLp.add_apply, n5LA_apply]
  fin_cases i <;> simp [n5_toE6_eq] <;> ring

theorem n5_frameVec_mul (P : Params) (γ y : H) (a : Fin 6) :
    frameVec P (γ * y) a = n5LA γ (frameVec P y a) := by
  ext i
  rw [n5LA_apply]
  fin_cases a <;> fin_cases i <;> simp [frameVec, PiLp.single_apply] <;> ring

theorem n5_L_mem {γ : H} (hγ : γ ∈ Gamma) : L γ ∈ Pihat := Nil.Pi_le_Pihat (GammaP_le_Pi (L_mem_GammaP hγ))

theorem n5_L_mem_Pi {γ : H} (hγ : γ ∈ Gamma) : L γ ∈ Pi := GammaP_le_Pi (L_mem_GammaP hγ)

/-- The differential of `L_γ` on `H°` is `n5LA γ`. -/
theorem n5_mfderiv_L {γ : H} (hγ : γ ∈ Gamma) (y : HcircOpens) (v : E6) :
    mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (actPihat ⟨L γ, n5_L_mem hγ⟩) y v = n5LA γ v := by
  obtain ⟨A, b, hz, hd⟩ := actPihat_mfderiv ⟨L γ, n5_L_mem hγ⟩
  rw [hd]
  have h1 := hz 1
  have h1' : toE6 (1 : H) = 0 := by ext i; fin_cases i <;> rfl
  simp only [L_apply, mul_one, h1', map_zero, zero_add] at h1
  have h2 := hz (toE6.symm v)
  simp only [L_apply, Equiv.apply_symm_apply] at h2
  rw [n5_toE6_mul, Equiv.apply_symm_apply, ← h1] at h2
  exact (add_right_cancel h2).symm

/-- `FF = frameExp(Fval)` at every point with `rmin > R` (from `FF_eq` at a lift, `mdl_lift_exists`). -/
theorem n5_FF_eq (I : ConstructionInput) (y : H) (hy : I.P.R < rmin I.P.L2 I.P.L3 I.P.LT y) :
    FF I (toE6 y) = frameExp I.P y (Fval I y) := by
  obtain ⟨c, hc⟩ := mdl_lift_exists I y hy
  have := FF_eq I c
  rw [hc] at this
  exact this.symm

/-- `formAt` and `Fval` agree. -/
theorem n5_formAt_Fval (I : ConstructionInput) (y : H) (u v : E6) : formAt I.F y u v = Fval I y ![u, v] := by
  unfold formAt
  by_cases hy : y ∈ Hcirc
  · rw [dif_pos hy]
    have hFv : Fval I y = (I.F.val ⟨y, hy⟩ : E6 [⋀^Fin 2]→L[ℝ] ℝ) := by unfold Fval; exact dif_pos hy
    rw [hFv]; rfl
  · rw [dif_neg hy]
    have hFv : Fval I y = 0 := by unfold Fval; exact dif_neg hy
    rw [hFv]; rfl

/-- `Γ`-invariance of the frame components of `F`. -/
theorem n5_Fval_mul (I : ConstructionInput) (hFe : FormEquivariant I.F) {γ : H} (hγ : γ ∈ Gamma) (y : H)
    (a b : Fin 6) :
    Fval I (γ * y) ![frameVec I.P (γ * y) a, frameVec I.P (γ * y) b] =
      Fval I y ![frameVec I.P y a, frameVec I.P y b] := by
  have hπ := n5_L_mem hγ
  rw [← n5_formAt_Fval, ← n5_formAt_Fval, n5_frameVec_mul, n5_frameVec_mul]
  by_cases hy : y ∈ Hcirc
  · have h := GaugeExtX.ngC_formAt_equiv hFe ⟨L γ, hπ⟩ (A := n5LA γ) (fun y' v => n5_mfderiv_L hγ y' v) y hy
      (frameVec I.P y a) (frameVec I.P y b)
    rw [wPihat_of_mem_Pi hπ (n5_L_mem_Pi hγ), one_mul] at h
    exact h
  · have hgy : γ * y ∉ Hcirc := by
      intro h'
      have := (Pihat_mem_Hcirc_iff hπ y).2 (by simpa using h')
      exact hy this
    unfold formAt
    rw [dif_neg hy, dif_neg hgy]

/-- **`FF` is `Γ`-invariant** at points with `rmin > R`. -/
theorem n5_FF_transl (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3) {γ : H}
    (hγ : γ ∈ Gamma) (y : H) (hy : I.P.R < rmin I.P.L2 I.P.L3 I.P.LT y) :
    FF I (toE6 (γ * y)) = FF I (toE6 y) := by
  obtain ⟨a, b, ω₂₄, ω₃₅, h24, h35, ha, hb, hFeq⟩ := hF.curv
  have hab : GaugeExtX.CurvAB I a b := ⟨ω₂₄, ω₃₅, h24, h35, ha, hb, hFeq⟩
  have hFe := GaugeExtX.ngC_F_equivariant I h23 a b hab
  have hy' : I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (γ * y) := by
    have := rmin_Pihat (L2 := I.P.L2) (L3 := I.P.L3) (LT := I.P.LT) (n5_L_mem hγ) y
    simp only [L_apply] at this
    rw [this]; exact hy
  rw [n5_FF_eq I _ hy', n5_FF_eq I _ hy]
  unfold frameExp
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  split_ifs
  · rw [n5_Fval_mul I hFe hγ y a' b']
  · rfl

/-- **The chart base map commutes with left translations.** -/
theorem n5_abxBase_mul (P : Params) (ρ : ℝ) (u : E6) (γ : H) (q : E7) :
    abxBase P ρ (toE6 (γ * toE6.symm u)) q = toE6 (γ * toE6.symm (abxBase P ρ u q)) := by
  ext i
  fin_cases i <;> simp [abxBase, abxCFt, n5_toE6_eq, n5_toE6_symm] <;> ring

/-- **Every plane is a lattice translate of the base plane of its family** (`npd_plane_to_base`, `γ` exposed). -/
theorem n5_plane_to_base (P : Params) (p : PlaneIdx) :
    ∃ γ ∈ Gamma, ∀ y, rPlane P.L2 P.L3 P.LT (npdBase p.F) (γ * y) = rPlane P.L2 P.L3 P.LT p y := by
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hT := P.LT_pos
  obtain ⟨a, b, c, hpar, hp⟩ := npd_toSet_eq p
  obtain ⟨a', b', c', hpar', hq⟩ := npd_toSet_eq (npdBase p.F)
  obtain ⟨γ, hγ, hL⟩ := lem_planes_d_transitive hpar hpar'
  have hπ : L γ ∈ Pihat := n5_L_mem hγ
  refine ⟨γ, hγ, fun y => ?_⟩
  obtain ⟨p', hp'⟩ := rPlane_Pihat (L2 := P.L2) (L3 := P.L3) (LT := P.LT) hπ p
  have hset : (L γ : H → H) '' p.toSet = (npdBase p.F).toSet := by rw [hp, hq]; exact hL
  have hy0 : ∃ y0, rPlane P.L2 P.L3 P.LT p y0 = 0 := by
    refine ⟨Phi p.F ⟨0, 0, 0, p.a, p.b, p.c⟩, ?_⟩
    simp [rPlane, Xpl, XP]
  obtain ⟨y0, hy0⟩ := hy0
  have hy0' : y0 ∈ p.toSet := (rPlane_eq_zero_iff h2 h3 hT p y0).1 hy0
  have hb0 : L γ y0 ∈ (npdBase p.F).toSet := hset ▸ ⟨y0, hy0', rfl⟩
  have hbz : rPlane P.L2 P.L3 P.LT (npdBase p.F) (L γ y0) = 0 := (rPlane_eq_zero_iff h2 h3 hT _ _).2 hb0
  have hpz : rPlane P.L2 P.L3 P.LT p' (L γ y0) = 0 := by rw [hp', hy0]
  have heq : p' = npdBase p.F := by
    by_contra hne
    exact tubes_disjoint hT P.L2_ge P.L3_ge hne (L γ y0) (by rw [hpz]; linarith) (by rw [hbz]; linarith)
  have := hp' y
  rw [heq] at this
  simpa using this

end ArrNearN5
end Approx
end EinsteinSmallDiameter
