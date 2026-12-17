import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesGAux1

/-!
# `exists_gaugeExt`: helper file 2: `gaugeG = dA` on the punctured `r₁`-tube (lemma NG2)
Copy of `BulkTorsion.dA_eq_Gloc` with the coefficients `a, b` given by `CurvAB`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

open Construction Construction.PrequantumCert Nil EndDefs AHEndModel

theorem ngB_omegaAB_apply (P : Params) (a b : ℝ) (x y : E6) :
    omegaAB P a b ![x, y] =
      2 * ((2 * Real.pi * P.gs * a) * (EuclideanSpace.proj (1 : Fin 6) x * EuclideanSpace.proj (3 : Fin 6) y -
            EuclideanSpace.proj (3 : Fin 6) x * EuclideanSpace.proj (1 : Fin 6) y) +
          (2 * Real.pi * P.gs * b) * (EuclideanSpace.proj (2 : Fin 6) x * EuclideanSpace.proj (4 : Fin 6) y -
            EuclideanSpace.proj (4 : Fin 6) x * EuclideanSpace.proj (2 : Fin 6) y)) := by
  unfold omegaAB
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, Curv.CD.wedge2_apply,
    smul_eq_mul]
  ring

/-- In the wide tube `0 < |X| < 3L_T/8` the chart point lies off all planes. -/
theorem ngB_mem_Hcirc (P : Params) (Fm : Fam) (n X : E3) (h0 : 0 < ‖X‖) (h1 : ‖X‖ < 3 * P.LT / 8) :
    chartF P Fm n X ∈ Hcirc := by
  intro hy
  rw [planeSet_eq_iUnion, Set.mem_iUnion] at hy
  obtain ⟨q, hq⟩ := hy
  have hq0 := (rPlane_eq_zero_iff P.L2_pos P.L3_pos P.LT_pos q _).mpr hq
  have hT := P.LT_pos
  by_cases hqb : q = (⟨Fm, 0, 0, 0, by simp [Fam.par]⟩ : PlaneIdx)
  · subst hqb
    rw [npd_rPlane_chartF] at hq0
    exact absurd hq0 h0.ne'
  · refine tubes_disjointW P.LT_pos P.L2_ge P.L3_ge hqb (chartF P Fm n X) (by rw [hq0]; linarith) ?_
    rw [npd_rPlane_chartF]; exact h1

/-- **Wide-tube formula**: `gaugeG = chartF^*I.F + 2g_sΩ` on `0 < |X| < 3L_T/8`. -/
theorem ngB_formula (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (Fm : Fam)
    (a b : ℝ) (hab : CurvAB I a b) (p : NX) (h0 : 0 < ‖p.2‖) (h1 : ‖p.2‖ < 3 * I.P.LT / 8) (u v : NX) :
    gaugeG I.P Fm a b p ![u, v] =
      formAt I.F (chartF I.P Fm p.1 p.2) (fderiv ℝ (npd6C I.P Fm) p u) (fderiv ℝ (npd6C I.P Fm) p v) +
        2 * I.P.gs * solidAngleT p u v := by
  obtain ⟨ω24, ω35, h24, h35, -, -, hFeq⟩ := hab
  have hy := ngB_mem_Hcirc I.P Fm p.1 p.2 h0 h1
  have hy' : chartF I.P Fm p.1 p.2 ∈ (HcircOpens : Set H) := hy
  have hT := I.P.LT_pos
  have hnu : Curv.CM.nu2P I.P (BulkTorsion.basePlane Fm) (npd6C I.P Fm p) < (3 * I.P.LT / 8) ^ 2 := by
    rw [BulkTorsion.nu2P_chart]
    nlinarith [norm_nonneg p.2]
  have e : toE6.symm (npd6C I.P Fm p) = chartF I.P Fm p.1 p.2 := by simp [npd6C]
  have hcur := Curv.CM.curvAt_eq_GlocP I.P h23 (BulkTorsion.basePlane Fm) (npd6C I.P Fm p) (by rw [e]; exact hy) hnu
    (fderiv ℝ (npd6C I.P Fm) p u) (fderiv ℝ (npd6C I.P Fm) p v)
  rw [e] at hcur
  have hmono := npd6_monoVal I.P Fm p u v
  have hX : Curv.CM.XplP I.P (BulkTorsion.basePlane Fm) = XplF I.P Fm := rfl
  rw [hX, hmono] at hcur
  obtain ⟨A24, hA24⟩ : ∃ g : E6 [⋀^Fin 2]→L[ℝ] ℝ, g = ω24.val ⟨chartF I.P Fm p.1 p.2, hy'⟩ := ⟨_, rfl⟩
  obtain ⟨A35, hA35⟩ : ∃ g : E6 [⋀^Fin 2]→L[ℝ] ℝ, g = ω35.val ⟨chartF I.P Fm p.1 p.2, hy'⟩ := ⟨_, rfl⟩
  obtain ⟨Fv, hFv'⟩ : ∃ g : E6 [⋀^Fin 2]→L[ℝ] ℝ, g = I.F.val ⟨chartF I.P Fm p.1 p.2, hy'⟩ := ⟨_, rfl⟩
  have hFv : Fv = Curv.curvAt I.P (chartF I.P Fm p.1 p.2) -
      (2 : ℝ) • ((2 * Real.pi * I.P.gs * a) • A24 + (2 * Real.pi * I.P.gs * b) • A35) := by
    rw [hFv', hA24, hA35, hFeq]
    simp only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_add, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, curvF_val' I.P h23]
    rfl
  set du := fderiv ℝ (npd6C I.P Fm) p u
  set dv := fderiv ℝ (npd6C I.P Fm) p v
  have hf0 : formAt I.F (chartF I.P Fm p.1 p.2) du dv = Fv ![du, dv] := by
    unfold formAt
    rw [dif_pos hy, hFv']
    rfl
  have hh24 : A24 ![du, dv] = EuclideanSpace.proj (1 : Fin 6) du * EuclideanSpace.proj (3 : Fin 6) dv -
      EuclideanSpace.proj (3 : Fin 6) du * EuclideanSpace.proj (1 : Fin 6) dv := by
    rw [hA24]; exact h24 _ _
  have hh35 : A35 ![du, dv] = EuclideanSpace.proj (2 : Fin 6) du * EuclideanSpace.proj (4 : Fin 6) dv -
      EuclideanSpace.proj (4 : Fin 6) du * EuclideanSpace.proj (2 : Fin 6) dv := by
    rw [hA35]; exact h35 _ _
  have hΩ : Construction.PrequantumCert.solidAngleT p u v =
      dotProduct (fun i => p.2 i) (crossProduct (fun i => u.2 i) (fun i => v.2 i)) / ‖p.2‖ ^ 3 := rfl
  rw [hf0, hFv, hΩ]
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, smul_eq_mul, hh24, hh35]
  unfold gaugeG
  have e2 : (⇑(fderiv ℝ (npd6C I.P Fm) p) ∘ ![u, v]) = ![du, dv] := by
    funext i; fin_cases i <;> rfl
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, e2, ContinuousAlternatingMap.sub_apply,
    ngB_omegaAB_apply]
  rw [hcur]
  ring

/-- **NG2 core**: `gaugeG = dA` on the punctured `r₁`-tube. -/
theorem ngB_eq_dA (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3) (Fm : Fam)
    (a b : ℝ) (hab : CurvAB I a b) (p : NX) (h0 : 0 < ‖p.2‖) (h1 : ‖p.2‖ < I.P.r1) (u v : NX) :
    gaugeG I.P Fm a b p ![u, v] = fderiv ℝ (I.N.A Fm) p u v - fderiv ℝ (I.N.A Fm) p v u := by
  have hr := I.P.r1_le
  have hT := I.P.LT_pos
  rw [ngB_formula I h23 Fm a b hab p h0 (by linarith) u v, Gauge8.gauge8_dA hF Fm p h0 h1 u v]
  rfl

end GaugeExtX
end Approx
end EinsteinSmallDiameter
