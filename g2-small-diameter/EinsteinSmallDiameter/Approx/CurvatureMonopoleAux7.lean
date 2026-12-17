import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux6
import EinsteinSmallDiameter.Approx.CurvatureClosedAux4c
import EinsteinSmallDiameter.Construction.PrequantumPLDefs

/-!
# `curvF_monopoleClause`: surjectivity of `dX` and the orientation clause

For the plane `p`, `X_p = nuP P p` is `N ∘ Φ_F⁻¹` with `N(z) = (L₂(z⁴−a), L₃(z⁵−b), L_T(z⁶−c−z²(z⁵−b)−z³(z⁴−a)))`.
* `surj_nuP`: `dX` is onto at every point (`Φ_F⁻¹` is a diffeomorphism of the chart, `phiE`, and `dN` is onto).
* `orient_P`: at the points of the plane `det(dX u, dX v, dX w) = L₂L₃L_T · T_F(u,v,w)` (`TF_eq_psi`: `T_F = η⁴⁵⁶(dΦ_F⁻¹ ·)`),
  hence `T_F · det ≥ 0`.
-/

open scoped ContDiff Manifold Topology
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CM
open Construction Nil Curv.CS Curv.CD Construction.PrequantumCert Assembly.Potentials

/-- `Φ_F` in the chart `toE6`. -/
noncomputable def phiE (F : Fam) : E6 → E6 := fun w => toE6 (Phi F (toE6.symm w))

lemma contDiff_phiE (F : Fam) : ContDiff ℝ ∞ (phiE F) := by
  have c : ∀ i : Fin 6, ContDiff ℝ ∞ (fun z : E6 => z i) := fun i => contDiff_coord i
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  have c3 := c 3
  have c4 := c 4
  have c5 := c 5
  rw [contDiff_piLp]
  intro i
  cases F
  · simp only [phiE, Phi, Equiv.Perm.coe_one, id_eq, Equiv.apply_symm_apply]
    exact c i
  · simp only [phiE, Phi, Phi3_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, toE6_c0, toE6_c1, toE6_c2, toE6_c3, toE6_c4, toE6_c5, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4, toE6_symm_y5, toE6_symm_y6] <;> fun_prop
  · simp only [phiE, Phi, Phi1_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, toE6_c0, toE6_c1, toE6_c2, toE6_c3, toE6_c4, toE6_c5, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4, toE6_symm_y5, toE6_symm_y6] <;> fun_prop
  · simp only [phiE, Phi, Phi2_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, toE6_c0, toE6_c1, toE6_c2, toE6_c3, toE6_c4, toE6_c5, toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4, toE6_symm_y5, toE6_symm_y6] <;> fun_prop

lemma psiE_phiE (F : Fam) (w : E6) : psiE F (phiE F w) = w := by simp [psiE, phiE]

lemma phiE_psiE (F : Fam) (w : E6) : phiE F (psiE F w) = w := by simp [psiE, phiE]

/-- The derivative of `Φ_F⁻¹` in the chart is onto. -/
lemma surj_fderiv_psiE (F : Fam) (w : E6) : Function.Surjective (fderiv ℝ (psiE F) w) := by
  intro x
  have h1 : DifferentiableAt ℝ (psiE F) (phiE F (psiE F w)) := ((contDiff_psiE F).differentiable (by simp)) _
  have h2 : DifferentiableAt ℝ (phiE F) (psiE F w) := ((contDiff_phiE F).differentiable (by simp)) _
  have hc : (psiE F ∘ phiE F) = id := funext (psiE_phiE F)
  refine ⟨fderiv ℝ (phiE F) (psiE F w) x, ?_⟩
  have h3 := fderiv_comp (psiE F w) h1 h2
  rw [hc, fderiv_id, phiE_psiE] at h3
  have h4 := congrArg (fun L => L x) h3
  simpa using h4.symm


lemma psiE_diff (F : Fam) (w : E6) (i : Fin 6) : DifferentiableAt ℝ (fun w' : E6 => psiE F w' i) w :=
  (((contDiff_coord i).comp (contDiff_psiE F)).differentiable (by simp)) w

lemma nuP_eq_psi (P : Params) (p : PlaneIdx) (w : E6) :
    nuP P p w 0 = P.L2 * (psiE p.F w 3 - p.a) ∧ nuP P p w 1 = P.L3 * (psiE p.F w 4 - p.b) ∧
    nuP P p w 2 = P.LT * (psiE p.F w 5 - p.c - psiE p.F w 1 * (psiE p.F w 4 - p.b) -
      psiE p.F w 2 * (psiE p.F w 3 - p.a)) := by
  obtain ⟨s0, s1, s2⟩ := shiftP_apply P p
  have hA : (((2 * (mnP p).1 : ℤ)) : ℝ) = (p.a : ℝ) := by rw [← mnP_a p]
  have hB : (((2 * (mnP p).2 : ℤ)) : ℝ) = (p.b : ℝ) := by rw [← mnP_b p]
  refine ⟨?_, ?_, ?_⟩
  · rw [nuP_eq, PiLp.sub_apply, fa_Xarr0, s0, hA, sub_zero]; rfl
  · rw [nuP_eq, PiLp.sub_apply, fa_Xarr1, s1, hB, sub_zero]; rfl
  · rw [nuP_eq, PiLp.sub_apply, fa_Xarr2, s2, hA, hB]
    show P.LT * (psiE p.F w 5 - psiE p.F w 1 * (psiE p.F w 4 - p.b) - psiE p.F w 2 * (psiE p.F w 3 - p.a)) - P.LT * p.c = _
    ring

lemma fderiv_nuP_formula (P : Params) (p : PlaneIdx) (w y : E6) :
    fderiv ℝ (nuP P p) w y 0 = P.L2 * fderiv ℝ (psiE p.F) w y 3 ∧
    fderiv ℝ (nuP P p) w y 1 = P.L3 * fderiv ℝ (psiE p.F) w y 4 ∧
    fderiv ℝ (nuP P p) w y 2 = P.LT * (fderiv ℝ (psiE p.F) w y 5 - psiE p.F w 1 * fderiv ℝ (psiE p.F) w y 4 -
      psiE p.F w 2 * fderiv ℝ (psiE p.F) w y 3 - fderiv ℝ (psiE p.F) w y 1 * (psiE p.F w 4 - p.b) -
      fderiv ℝ (psiE p.F) w y 2 * (psiE p.F w 3 - p.a)) := by
  have hψ := psiE_diff p.F w
  have e0 : (fun w' => nuP P p w' 0) = fun w' => P.L2 * (psiE p.F w' 3 - p.a) :=
    funext fun w' => (nuP_eq_psi P p w').1
  have e1 : (fun w' => nuP P p w' 1) = fun w' => P.L3 * (psiE p.F w' 4 - p.b) :=
    funext fun w' => (nuP_eq_psi P p w').2.1
  have e2 : (fun w' => nuP P p w' 2) = fun w' => P.LT * (psiE p.F w' 5 - p.c - psiE p.F w' 1 * (psiE p.F w' 4 - p.b) -
      psiE p.F w' 2 * (psiE p.F w' 3 - p.a)) := funext fun w' => (nuP_eq_psi P p w').2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [fderiv_nuP_apply, e0]
    simp (disch := first | fun_prop | exact hψ _) only [fderiv_fun_mul, fderiv_fun_sub, fderiv_sub_const, fderiv_const_apply,
      fderiv_fun_const, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Pi.zero_apply, ContinuousLinearMap.zero_apply, sub_zero, smul_zero, add_zero, zero_add, mul_zero, ← fderiv_psiE_comp]
  · rw [fderiv_nuP_apply, e1]
    simp (disch := first | fun_prop | exact hψ _) only [fderiv_fun_mul, fderiv_fun_sub, fderiv_sub_const, fderiv_const_apply,
      fderiv_fun_const, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Pi.zero_apply, ContinuousLinearMap.zero_apply, sub_zero, smul_zero, add_zero, zero_add, mul_zero, ← fderiv_psiE_comp]
  · rw [fderiv_nuP_apply, e2]
    simp (disch := first | fun_prop | exact hψ _) only [fderiv_fun_mul, fderiv_fun_sub, fderiv_sub_const, fderiv_const_apply,
      fderiv_fun_const, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Pi.zero_apply, ContinuousLinearMap.zero_apply, sub_zero, smul_zero, add_zero, zero_add, mul_zero, ← fderiv_psiE_comp]
    ring

lemma surj_nuP (P : Params) (p : PlaneIdx) (w : E6) : Function.Surjective (fderiv ℝ (nuP P p) w) := by
  intro tt
  have hT := P.LT_pos
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  let x : E6 := toE6 ⟨0, 0, 0, tt 0 / P.L2, tt 1 / P.L3,
    tt 2 / P.LT + psiE p.F w 1 * (tt 1 / P.L3) + psiE p.F w 2 * (tt 0 / P.L2)⟩
  obtain ⟨y, hy⟩ := surj_fderiv_psiE p.F w x
  refine ⟨y, ?_⟩
  obtain ⟨f0, f1, f2⟩ := fderiv_nuP_formula P p w y
  have d1 : fderiv ℝ (psiE p.F) w y 1 = 0 := by rw [hy]; rfl
  have d2 : fderiv ℝ (psiE p.F) w y 2 = 0 := by rw [hy]; rfl
  have d3 : fderiv ℝ (psiE p.F) w y 3 = tt 0 / P.L2 := by rw [hy]; rfl
  have d4 : fderiv ℝ (psiE p.F) w y 4 = tt 1 / P.L3 := by rw [hy]; rfl
  have d5 : fderiv ℝ (psiE p.F) w y 5 = tt 2 / P.LT + psiE p.F w 1 * (tt 1 / P.L3) + psiE p.F w 2 * (tt 0 / P.L2) := by
    rw [hy]; rfl
  funext i
  fin_cases i
  · show fderiv ℝ (nuP P p) w y 0 = tt 0
    rw [f0, d3]; field_simp
  · show fderiv ℝ (nuP P p) w y 1 = tt 1
    rw [f1, d4]; field_simp
  · show fderiv ℝ (nuP P p) w y 2 = tt 2
    rw [f2, d1, d2, d3, d4, d5]; field_simp; ring


lemma det3_expand (y : H) (i j k : Fin 6) (u v w : Fin 6 → ℝ) :
    det3 y i j k u v w =
      etaAt y u i * (etaAt y v j * etaAt y w k - etaAt y w j * etaAt y v k) -
      etaAt y v i * (etaAt y u j * etaAt y w k - etaAt y w j * etaAt y u k) +
      etaAt y w i * (etaAt y u j * etaAt y v k - etaAt y v j * etaAt y u k) := by
  unfold det3
  rw [Matrix.det_fin_three]
  simp [Matrix.of_apply]
  ring

lemma etaAt_0 (y : H) (v : Fin 6 → ℝ) : etaAt y v 0 = v 0 - y.y2 * v 2 - y.y4 * v 4 := rfl
lemma etaAt_1 (y : H) (v : Fin 6 → ℝ) : etaAt y v 1 = v 1 := rfl
lemma etaAt_2 (y : H) (v : Fin 6 → ℝ) : etaAt y v 2 = v 2 := rfl
lemma etaAt_3 (y : H) (v : Fin 6 → ℝ) : etaAt y v 3 = v 3 := rfl
lemma etaAt_4 (y : H) (v : Fin 6 → ℝ) : etaAt y v 4 = v 4 := rfl
lemma etaAt_5 (y : H) (v : Fin 6 → ℝ) : etaAt y v 5 = v 5 - y.y2 * v 4 - y.y3 * v 3 := rfl

lemma TF_eq_psi (F : Fam) (z u v t : E6) :
    TF F (toE6.symm z) (fun i => u i) (fun i => v i) (fun i => t i) =
      det3 (toE6.symm (psiE F z)) 3 4 5 (fun i => fderiv ℝ (psiE F) z u i) (fun i => fderiv ℝ (psiE F) z v i)
        (fun i => fderiv ℝ (psiE F) z t i) := by
  have c : ∀ i : Fin 6, DifferentiableAt ℝ (fun w : E6 => w i) z :=
    fun i => (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).differentiableAt
  cases F
  all_goals
    simp only [TF, det3_expand, etaAt_0, etaAt_1, etaAt_2, etaAt_3, etaAt_4, etaAt_5, fderiv_psiE_comp,
      toE6_symm_y1, toE6_symm_y2, toE6_symm_y3, toE6_symm_y4, toE6_symm_y5, toE6_symm_y6]
    simp only [psiE_F0, psiE_F3_0, psiE_F3_1, psiE_F3_2, psiE_F3_3, psiE_F3_4, psiE_F3_5,
      psiE_F1_0, psiE_F1_1, psiE_F1_2, psiE_F1_3, psiE_F1_4, psiE_F1_5,
      psiE_F2_0, psiE_F2_1, psiE_F2_2, psiE_F2_3, psiE_F2_4, psiE_F2_5]
    simp (disch := first | fun_prop | exact c _) only [fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul, fderiv_fun_neg,
      fderiv_sub_const, fderiv_const, fderiv_fun_const, fderiv_const_apply, fderiv_coord,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply, Pi.zero_apply, ContinuousLinearMap.zero_apply, smul_eq_mul]
    try ring


lemma det_rows3 (a b c : Fin 3 → ℝ) :
    Matrix.det (Matrix.of ![a, b, c]) =
      a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0) := by
  rw [Matrix.det_fin_three]
  simp [Matrix.of_apply]
  ring

lemma orient_P (P : Params) (p : PlaneIdx) (w : E6) (hw : toE6.symm w ∈ p.toSet) (u v t : E6) :
    0 ≤ TF p.F (toE6.symm w) (fun i => EuclideanSpace.proj i u) (fun i => EuclideanSpace.proj i v)
        (fun i => EuclideanSpace.proj i t) *
      Matrix.det (Matrix.of ![fderiv ℝ (nuP P p) w u, fderiv ℝ (nuP P p) w v, fderiv ℝ (nuP P p) w t]) := by
  have hT := P.LT_pos
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  obtain ⟨x, hx, hxw⟩ := hw
  have hψ : psiE p.F w = toE6 x := by
    have : (Phi p.F)⁻¹ (toE6.symm w) = x := by rw [← hxw]; simp
    simp only [psiE, this]
  have ha : psiE p.F w 3 = p.a := by rw [hψ]; exact_mod_cast hx.1
  have hb : psiE p.F w 4 = p.b := by rw [hψ]; exact_mod_cast hx.2.1
  have hTF := TF_eq_psi p.F w u v t
  have hdet : Matrix.det (Matrix.of ![fderiv ℝ (nuP P p) w u, fderiv ℝ (nuP P p) w v, fderiv ℝ (nuP P p) w t]) =
      P.L2 * P.L3 * P.LT * TF p.F (toE6.symm w) (fun i => EuclideanSpace.proj i u) (fun i => EuclideanSpace.proj i v)
        (fun i => EuclideanSpace.proj i t) := by
    show _ = P.L2 * P.L3 * P.LT * TF p.F (toE6.symm w) (fun i => u i) (fun i => v i) (fun i => t i)
    rw [hTF, det_rows3, det3_expand]
    obtain ⟨u0, u1, u2⟩ := fderiv_nuP_formula P p w u
    obtain ⟨v0, v1, v2⟩ := fderiv_nuP_formula P p w v
    obtain ⟨t0, t1, t2⟩ := fderiv_nuP_formula P p w t
    simp only [etaAt_0, etaAt_1, etaAt_2, etaAt_3, etaAt_4, etaAt_5, toE6_symm_y2, toE6_symm_y3, u0, u1, u2, v0, v1, v2,
      t0, t1, t2, ha, hb]
    ring
  rw [hdet]
  have hc : 0 < P.L2 * P.L3 * P.LT := by positivity
  generalize TF p.F (toE6.symm w) (fun i => EuclideanSpace.proj i u) (fun i => EuclideanSpace.proj i v)
    (fun i => EuclideanSpace.proj i t) = T
  nlinarith [sq_nonneg T, mul_nonneg hc.le (sq_nonneg T)]

end CM
end Curv
end Approx
end EinsteinSmallDiameter
