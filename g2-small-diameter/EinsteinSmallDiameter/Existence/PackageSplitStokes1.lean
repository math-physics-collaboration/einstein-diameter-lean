import EinsteinSmallDiameter.Existence.SolvInstJetAuxN3
import EinsteinSmallDiameter.Existence.SpacesIntegrals

/-!
# Stokes for `C¹` 6-forms: `∫ topRatio_φ(dβ) dμ = 0` (helper of `piK4_P_formula`, `piK4_mu_bound`)

`ps_integral_mextDeriv_C1`: the `C¹` version of `SolvJetAux.nj_integral_mextDeriv` (same proof; the only
changes are that `hβ` is `C¹` and `dβ` is then only a continuous form).
-/

open scoped Manifold ContDiff
open Bundle TauCeti MeasureTheory
namespace EinsteinSmallDiameter
namespace Existence
local notation "𝓘₇" => 𝓘(ℝ, E7)
namespace SolvJetAux
open G2 E7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
theorem ps_integral_mextDeriv_C1 (D : G2Datum) (β : TauCeti.RoughForm 𝓘₇ D.M ℝ 6)
    (hβ : TauCeti.IsSmoothForm 𝓘₇ 1 β) :
    ∫ z, topRatio (atPoint (k := 3) D.φ z.ofWithMetric)
        (atPoint (k := 7) (TauCeti.mextDeriv β) z.ofWithMetric) ∂Models.normVol D = 0 := by
  obtain ⟨o, ho⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  let g := Assembly.formMetric D
  letI : MeasurableSpace D.M := borel D.M
  haveI : BorelSpace D.M := ⟨rfl⟩
  letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘₇ ∞ E7 (fun x : D.M => TangentSpace 𝓘₇ x) :=
    inferInstanceAs (letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) := ⟨g.toRiemannianMetric⟩
      IsContMDiffRiemannianBundle 𝓘₇ ∞ E7 (fun x : D.M => TangentSpace 𝓘₇ x))
  letI : IsContinuousRiemannianBundle E7 (fun x : D.M => TangentSpace 𝓘₇ x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hdβ : TauCeti.IsSmoothForm 𝓘₇ 0 (TauCeti.mextDeriv β) :=
    TauCeti.isSmoothForm_mextDeriv hβ (by simp)
  let u : D.M → ℝ := fun x => topRatio (atPoint (k := 3) D.φ x)
    (atPoint (k := 7) (TauCeti.mextDeriv β) x)
  have hucont : Continuous u := by
    have hG : ContinuousOn (fun p : Alt 3 × Alt 3 × Alt 7 => topRatio p.1 p.2.2) {p | IsPositive p.1} :=
      (sdo_contDiffOn_topRatioG (f := fun p : Alt 3 × Alt 3 × Alt 7 => p.1)
        (g := fun p : Alt 3 × Alt 3 × Alt 7 => p.2.2) contDiff_fst.contDiffOn
        (contDiff_snd.comp contDiff_snd).contDiffOn (fun p hp => hp)).continuousOn
    exact sia_continuous_natural (M := D.M) (k₁ := 3) (k₂ := 7) (fun w _ b => topRatio w b) hG
      (fun w hw B a b => sia_topRatio_natural hw B b) D.φ (D.smooth.of_le (by simp)) D.positive
      D.φ (D.smooth.of_le (by simp)) (TauCeti.mextDeriv β) hdβ
  have hform : TauCeti.mextDeriv β = fun x => u x • TauCeti.riemannianVolumeForm o x := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    have := nj_top_eq_ratio_rvf D o ho x (atPoint (k := 7) (TauCeti.mextDeriv β) x) v
    exact this
  have hstokes : TauCeti.integralTopForm o (TauCeti.mextDeriv β) = 0 :=
    TauCeti.integralTopForm_mextDeriv_eq_zero o hβ
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  have h2 := TauCeti.WithMetric.integral_comp_ofWithMetric g (fun x => u x)
  show D.intU u = 0
  unfold G2Datum.intU Models.normVol
  rw [integral_smul_measure, h2]
  rw [← TauCeti.integralTopForm_smul_riemannianVolumeForm o hucont (HasCompactSupport.of_compactSpace u),
    ← hform, hstokes]
  simp

section Leib
variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]

theorem ps_mdiff_of_C1 {k : ℕ} {φ : TauCeti.RoughForm 𝓘₇ M ℝ k}
    (h : TauCeti.IsSmoothForm 𝓘₇ 1 φ) (x : M) :
    MDifferentiableAt 𝓘₇ (𝓘(ℝ, E7).prod 𝓘(ℝ, E7 [⋀^Fin k]→L[ℝ] ℝ))
      (fun y ↦ Bundle.TotalSpace.mk' (E7 [⋀^Fin k]→L[ℝ] ℝ) y (φ y)) x :=
  (((TauCeti.isSmoothForm_def 1 φ).mp h) x).mdifferentiableAt (by simp)

omit [IsManifold 𝓘₇ ∞ M] in
theorem ps_wedge_ev {k l : ℕ} (φ : TauCeti.RoughForm 𝓘₇ M ℝ k) (ψ : TauCeti.RoughForm 𝓘₇ M ℝ l) (x : M) :
    atPoint (TauCeti.RoughForm.wedge φ ψ) x = ContinuousAlternatingMap.wedge (atPoint φ x) (atPoint ψ x) := by
  rw [TauCeti.RoughForm.wedge_def, atPoint, TauCeti.RoughForm.wedgeWith_apply']
  rfl

/-- generic Leibniz rule (no numerals). -/
theorem ps_leib_gen {k l : ℕ} (κ : TauCeti.RoughForm 𝓘₇ M ℝ k) (η : TauCeti.RoughForm 𝓘₇ M ℝ l)
    (hκ : TauCeti.IsSmoothForm 𝓘₇ 1 κ) (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (x : M)
    (v : Fin (k + l + 1) → TangentSpace 𝓘₇ x) :
    TauCeti.mextDeriv (TauCeti.RoughForm.wedge κ η) x v =
      (ContinuousAlternatingMap.wedge (atPoint (TauCeti.mextDeriv κ) x) (atPoint η x))
        (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) +
      (-1 : ℝ) ^ k • (ContinuousAlternatingMap.wedge (atPoint κ x) (atPoint (TauCeti.mextDeriv η) x))
        (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) := by
  have h := TauCeti.mextDeriv_wedge (ps_mdiff_of_C1 hκ x) (ps_mdiff_of_C1 hη x) v
  rw [h]
  rfl

set_option maxRecDepth 100000 in
theorem t1 (κ η : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hκ : TauCeti.IsSmoothForm 𝓘₇ 1 κ)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (x : M) (v : Fin 7 → E7) : True := by
  have h := ps_leib_gen (k := 3) (l := 3) κ η hκ hη x v
  trivial

theorem ps_cast3 (v : Fin 7 → E7) : (v ∘ Fin.cast (show 3 + 1 + 3 = 3 + 3 + 1 by omega)) = v := by
  funext i; rfl

theorem ps_cast4 (v : Fin 7 → E7) : (v ∘ Fin.cast (show 3 + (3 + 1) = 3 + 3 + 1 by omega)) = v := by
  funext i; rfl

theorem ps_real_alg (D a b a' b' : ℝ) (h : D = a + (-1 : ℝ) ^ 3 • b) (ha : a = a') (hb : b = b') :
    D = a' - b' := by
  subst ha hb
  rw [h, smul_eq_mul]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem ps_leib33 (κ η : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hκ : TauCeti.IsSmoothForm 𝓘₇ 1 κ)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (x : M) (A B : Alt 7)
    (hA : A = ContinuousAlternatingMap.wedge (k := 4) (l := 3) (atPoint (k := 4) (TauCeti.mextDeriv κ) x : Alt 4)
        (atPoint (k := 3) η x))
    (hB : B = ContinuousAlternatingMap.wedge (k := 3) (l := 4) (atPoint (k := 3) κ x)
        (atPoint (k := 4) (TauCeti.mextDeriv η) x : Alt 4)) :
    (atPoint (k := 7) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge κ η)) x : Alt 7) = A - B := by
  subst hA hB
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h := ps_leib_gen (k := 3) (l := 3) κ η hκ hη x v
  rw [ps_cast3] at h
  rw [ContinuousAlternatingMap.sub_apply]
  exact ps_real_alg _ _ _ _ _ h (by rfl) (by rfl)

end Leib

theorem ps_wedge_comm_even {k l : ℕ} (hkl : (-1 : ℝ) ^ (k * l) = 1) (a : Alt k) (b : Alt l)
    (v : Fin (k + l) → E7) :
    (ContinuousAlternatingMap.wedge a b) v =
      (ContinuousAlternatingMap.wedge b a) (v ∘ Fin.cast (Nat.add_comm l k)) := by
  have h := ContinuousAlternatingMap.wedge_comm a b v
  rw [hkl, one_smul] at h
  exact h

theorem ps_cast_test (v : Fin 7 → E7) :
    ∀ W : Alt (3 + 4), W (v ∘ Fin.cast (Nat.add_comm 3 4)) = W v := fun W => rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem ps_wedge_comm43 (a : Alt 4) (b : Alt 3) :
    (ContinuousAlternatingMap.wedge (k := 4) (l := 3) a b : Alt 7) =
      (ContinuousAlternatingMap.wedge (k := 3) (l := 4) b a : Alt 7) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h := ps_wedge_comm_even (k := 4) (l := 3) (by norm_num) a b v
  exact h.trans (ps_cast_test v (ContinuousAlternatingMap.wedge (k := 3) (l := 4) b a))

theorem ps_topRatio_add (w : Alt 3) (a b : Alt 7) :
    topRatio w (a + b) = topRatio w a + topRatio w b := by
  simp [topRatio, add_div]

theorem ps_topRatio_smul (w : Alt 3) (c : ℝ) (a : Alt 7) :
    topRatio w (c • a) = c * topRatio w a := by
  simp [topRatio, mul_div_assoc]

theorem ps_topRatio_sub (w : Alt 3) (a b : Alt 7) : topRatio w (a - b) = topRatio w a - topRatio w b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ps_topRatio_add, ← neg_one_smul ℝ b, ps_topRatio_smul]
  ring

theorem ps_topRatio_abs (w : Alt 3) (D A B A' : Alt 7) (h : D = A - B) (h2 : A = A') :
    topRatio w D = topRatio w A' - topRatio w B := by
  subst h2 h
  exact ps_topRatio_sub w _ _

theorem ps_topRatio_leib {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M] (w : Alt 3)
    (κ η : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hκ : TauCeti.IsSmoothForm 𝓘₇ 1 κ)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (x : M) :
    topRatio w (atPoint (k := 7) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge κ η)) x) =
      topRatio w (ContinuousAlternatingMap.wedge (atPoint (k := 3) η x)
          (atPoint (k := 4) (TauCeti.mextDeriv κ) x)) -
        topRatio w (ContinuousAlternatingMap.wedge (atPoint (k := 3) κ x)
          (atPoint (k := 4) (TauCeti.mextDeriv η) x)) :=
  ps_topRatio_abs w _ _ _ _ (ps_leib33 κ η hκ hη x _ _ rfl rfl)
    (ps_wedge_comm43 (atPoint (k := 4) (TauCeti.mextDeriv κ) x) (atPoint (k := 3) η x))

/-- **Stokes for `C¹` forms:** `∫ κ∧dη/vol dμ = ∫ η∧dκ/vol dμ` for `κ, η` of class `C¹`. -/
theorem ps_stokes_pair (D : G2Datum) (κ η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hκ : TauCeti.IsSmoothForm 𝓘₇ 1 κ) (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) :
    ∫ z, siaI D κ (TauCeti.mextDeriv η) z.ofWithMetric ∂Models.normVol D =
      ∫ z, siaI D η (TauCeti.mextDeriv κ) z.ofWithMetric ∂Models.normVol D := by
  have hβ : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.RoughForm.wedge κ η) := TauCeti.IsSmoothForm.wedge hκ hη
  have hS := ps_integral_mextDeriv_C1 D _ hβ
  have hκ0 : TauCeti.IsSmoothForm 𝓘₇ 0 (TauCeti.mextDeriv κ) := TauCeti.isSmoothForm_mextDeriv hκ (by simp)
  have hη0 : TauCeti.IsSmoothForm 𝓘₇ 0 (TauCeti.mextDeriv η) := TauCeti.isSmoothForm_mextDeriv hη (by simp)
  have i1 := G2Datum.sia_piK4_integrable D κ (hκ.of_le (by simp)) (TauCeti.mextDeriv η) hη0
  have i2 := G2Datum.sia_piK4_integrable D η (hη.of_le (by simp)) (TauCeti.mextDeriv κ) hκ0
  have hfun : (fun z : TauCeti.WithMetric (Assembly.formMetric D) =>
      topRatio (atPoint (k := 3) D.φ z.ofWithMetric)
        (atPoint (k := 7) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge κ η)) z.ofWithMetric)) =
      fun z => siaI D η (TauCeti.mextDeriv κ) z.ofWithMetric - siaI D κ (TauCeti.mextDeriv η) z.ofWithMetric :=
    funext fun z => ps_topRatio_leib _ κ η hκ hη _
  rw [hfun, integral_sub i2 i1] at hS
  linarith

end SolvJetAux
end Existence
end EinsteinSmallDiameter
