import EinsteinSmallDiameter.Approx.BetaBound1

/-!
# `bt_beta_bound`, part 6: frame components of `β` from those of `R_σ`

`betaAt_comp`: for `y` off the planes, `β(E_a,E_b)(y) = Σ_F s_a s_b Rc(π a, π b)(Φ_F⁻¹y) − ω(E_a,E_b)` with `ω` of constant frame components.
`RcBoundStmt`: the analytic input (frame derivatives of `Rc`), proved in `BetaBound8`; `bt_beta_of_Rc` : `BetaBoundStmt` from it.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials
open Construction.PrequantumCert (Form2 ChargeForm IsEta24 IsEta35)

theorem eta24_eval (P : Params) (y : H) (a b : Fin 6) :
    EuclideanSpace.proj (1 : Fin 6) (![frameVec P y a, frameVec P y b] 0) *
        EuclideanSpace.proj (3 : Fin 6) (![frameVec P y a, frameVec P y b] 1) -
      EuclideanSpace.proj (3 : Fin 6) (![frameVec P y a, frameVec P y b] 0) *
        EuclideanSpace.proj (1 : Fin 6) (![frameVec P y a, frameVec P y b] 1) =
      P.L2⁻¹ * P.L2⁻¹ * evp 1 3 a b := by
  fin_cases a <;> fin_cases b <;> simp [frameVec, evp]

theorem eta35_eval (P : Params) (y : H) (a b : Fin 6) :
    EuclideanSpace.proj (2 : Fin 6) (![frameVec P y a, frameVec P y b] 0) *
        EuclideanSpace.proj (4 : Fin 6) (![frameVec P y a, frameVec P y b] 1) -
      EuclideanSpace.proj (4 : Fin 6) (![frameVec P y a, frameVec P y b] 0) *
        EuclideanSpace.proj (2 : Fin 6) (![frameVec P y a, frameVec P y b] 1) =
      P.L3⁻¹ * P.L3⁻¹ * evp 2 4 a b := by
  fin_cases a <;> fin_cases b <;> simp [frameVec, evp]

/-- `g_σ` is differentiable at `Φ_F⁻¹ y` for `y` off all planes. -/
theorem gσ_diff_psi (P : Params) (h23 : P.L2 = P.L3) (F : Fam) (y : H)
    (hy : 0 < rmin P.L2 P.L3 P.LT y) : DifferentiableAt ℝ (gσ P) (psiE F (toE6 y)) := by
  have hpl : ∀ p : PlaneIdx, p.F = F → rmin P.L2 P.L3 P.LT y ≤ rPlane P.L2 P.L3 P.LT p y :=
    fun p _ => rmin_le_rPlane _ _ _ p y
  obtain ⟨V, hVo, hwV, hVs⟩ := gσ_openSmooth P h23 (psiE F (toE6 y)) _ hy (hz_transport P F y _ hpl)
  exact (hVs _ hwV).differentiableAt (by simp)

/-- **Frame components of `β`.** -/
theorem betaAt_comp (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3) :
    ∃ a' b' : ℝ, |a'| ≤ 1 / 8 ∧ |b'| ≤ 1 / 8 ∧ ∀ y : H, 0 < rmin I.P.L2 I.P.L3 I.P.LT y → ∀ a b : Fin 6,
      betaAt I y ![frameVec I.P y a, frameVec I.P y b] =
        ∑ F : Fin 4, psiSign (famOf F) a * psiSign (famOf F) b *
          Rc I.P (psiPerm (famOf F) a) (psiPerm (famOf F) b) (psiE (famOf F) (toE6 y)) -
        2 * ((2 * Real.pi * I.P.gs * a') * (I.P.L2⁻¹ * I.P.L2⁻¹ * evp 1 3 a b) +
          (2 * Real.pi * I.P.gs * b') * (I.P.L3⁻¹ * I.P.L3⁻¹ * evp 2 4 a b)) := by
  obtain ⟨⟨a', b', ω24, ω35, h24, h35, ha, hb, hFeq⟩, -⟩ := hF
  refine ⟨a', b', ha, hb, fun y hy a b => ?_⟩
  have hc : y ∈ Hcirc := (rmin_pos_iff I.P.L2_pos I.P.L3_pos I.P.LT_pos _).1 hy
  have hy' : y ∈ (HcircOpens : Set H) := hc
  obtain ⟨A24, hA24⟩ : ∃ g : E6 [⋀^Fin 2]→L[ℝ] ℝ, g = ω24.val ⟨y, hy'⟩ := ⟨_, rfl⟩
  obtain ⟨A35, hA35⟩ : ∃ g : E6 [⋀^Fin 2]→L[ℝ] ℝ, g = ω35.val ⟨y, hy'⟩ := ⟨_, rfl⟩
  have hFv : Fval I y = curvAt I.P y -
      (2 : ℝ) • ((2 * Real.pi * I.P.gs * a') • A24 + (2 * Real.pi * I.P.gs * b') • A35) := by
    obtain ⟨Fv, hFv'⟩ : ∃ g : E6 [⋀^Fin 2]→L[ℝ] ℝ, g = I.F.val ⟨y, hy'⟩ := ⟨_, rfl⟩
    have e1 : Fval I y = I.F.val ⟨y, hy'⟩ := by
      unfold Fval; exact dif_pos hy'
    rw [e1, ← hFv', hFv', hA24, hA35, hFeq]
    simp only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_add, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, curvF_val' I.P h23]
    rfl
  have e24 : ∀ a b : Fin 6, A24 ![frameVec I.P y a, frameVec I.P y b] = I.P.L2⁻¹ * I.P.L2⁻¹ * evp 1 3 a b := by
    intro a b
    rw [hA24]
    exact (h24 _ _).trans (eta24_eval I.P y a b)
  have e35 : ∀ a b : Fin 6, A35 ![frameVec I.P y a, frameVec I.P y b] = I.P.L3⁻¹ * I.P.L3⁻¹ * evp 2 4 a b := by
    intro a b
    rw [hA35]
    exact (h35 _ _).trans (eta35_eval I.P y a b)
  have hsum : ∑ F ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam), pull2 (⇑(Phi F)⁻¹) (Gsigma I.P) y =
      ∑ F : Fin 4, pull2 (⇑(Phi (famOf F))⁻¹) (Gsigma I.P) y := by
    rw [Fin.sum_univ_four]
    simp [famOf, Finset.sum_insert]
    abel
  have hbeta : betaAt I y = ∑ F : Fin 4, (pull2 (⇑(Phi (famOf F))⁻¹) (Gsigma I.P) y +
        starPerpF I.P F y (dH (hFi I.P F) y)) -
      (2 : ℝ) • ((2 * Real.pi * I.P.gs * a') • A24 + (2 * Real.pi * I.P.gs * b') • A35) := by
    unfold betaAt
    rw [hFv, Finset.sum_add_distrib]
    unfold curvAt
    rw [hsum]
    abel
  rw [hbeta]
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply]
  rw [Finset.sum_congr rfl (fun F _ => beta_family_comp I.P F y (gσ_diff_psi I.P h23 (famOf F) y hy) a b)]
  rw [e24, e35]
  simp only [smul_eq_mul]

end EinsteinSmallDiameter.Approx.BulkTorsion
