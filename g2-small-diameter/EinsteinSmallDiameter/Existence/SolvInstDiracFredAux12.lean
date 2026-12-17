import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux11

/-!
# `index_nonneg_dirac1`, auxiliary file 12: `DiracIdx.symStmt`

`key_inner`: for smooth `(V,u)`, `(W,w)`,
`⟪ι(W,w), Q₀(V,u) - κ ι(V,u)⟫ = ∫ topRatio(n(W,w) ∧ dn(V,u)) dνol` (with `cc = -4`);
`symStmt`: this is symmetric (Stokes, `SolvJetAux.ps_stokes_pair`), hence `⟪ιy, Q₀x - κιx⟫`
is symmetric on `H¹(TM) × H¹` by density and continuity.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 200000

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracSym

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

open DiracIdx

variable {D : G2Datum}

set_option maxHeartbeats 1600000 in
/-- The pointwise identity behind `key_inner`. -/
theorem pt_sum (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ)
    (W : (x : D.M) → TangentSpace 𝓘₇ x) (w : D.M → ℝ)
    (hV : SmoothVF D.toSevenManifold V) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u)
    (cd F : TauCeti.RoughForm 𝓘₇ D.M ℝ 0)
    (hcdd : (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)) :
      TauCeti.RoughForm 𝓘₇ D.M ℝ 0) = cd)
    (hFd : (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from
      fun x => rho1L D x (V x) + rho2L D x (TauCeti.RoughForm.ofFunction 𝓘₇ u x)) = F) (p : D.M) :
    innerKφ (D.φ p) (atPoint (k := 1) (flatφ D.φ W) p) (atPoint (k := 1) (diracS D 0 V u) p) +
    innerKφ (D.φ p) (atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ w) p)
      (atPoint (k := 0) (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from
        fun x => (-4 : ℝ) • cd x + (1 : ℝ) • F x) p) =
    siaI D (nF D W w) (muGen D.φ V u) p := by
  have h0 := innerKφ_zero_forms (D.φ p) (atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ w) p)
    (atPoint (k := 0) (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from
      fun x => (-4 : ℝ) • cd x + (1 : ℝ) • F x) p)
  have key : (atPoint (k := 0) (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from
      fun x => (-4 : ℝ) • cd x + (1 : ℝ) • F x) p : Alt 0) 0 =
      (-4 : ℝ) * codiff1 D.φ (flatφ D.φ V) p + 1 * ((rho1L D p (V p) : Alt 0) 0 +
        (rho2L D p ((TauCeti.RoughForm.ofFunction 𝓘₇ u) p) : Alt 0) 0) := by
    rw [← hcdd, ← hFd]
    rfl
  have hw0 : (atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ w) p : Alt 0) 0 = w p := rfl
  rw [inner_flat_dirac D V u W p, h0, key, hw0, siaI_nF, Lam_eq D V hV u hu p, ← F_pt]
  ring

theorem pairK_eq_at {k : ℕ} (a b : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (z : TauCeti.WithMetric (Assembly.formMetric D)) :
    pairK D a b z = innerKφ (D.φ z.ofWithMetric) (atPoint (k := k) a z.ofWithMetric)
      (atPoint (k := k) b z.ofWithMetric) := rfl

set_option maxHeartbeats 1600000 in
/-- `pt_sum` in terms of `pairK`. -/
theorem pt_sum_pairK (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ)
    (W : (x : D.M) → TangentSpace 𝓘₇ x) (w : D.M → ℝ)
    (hV : SmoothVF D.toSevenManifold V) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u)
    (cd F : TauCeti.RoughForm 𝓘₇ D.M ℝ 0)
    (hcdd : (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)) :
      TauCeti.RoughForm 𝓘₇ D.M ℝ 0) = cd)
    (hFd : (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from
      fun x => rho1L D x (V x) + rho2L D x (TauCeti.RoughForm.ofFunction 𝓘₇ u x)) = F)
    (z : TauCeti.WithMetric (Assembly.formMetric D)) :
    pairK D (flatφ D.φ W) (diracS D 0 V u) z +
      pairK D (TauCeti.RoughForm.ofFunction 𝓘₇ w) (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from
        fun x => (-4 : ℝ) • cd x + (1 : ℝ) • F x) z =
    siaI D (nF D W w) (muGen D.φ V u) z.ofWithMetric := by
  rw [pairK_eq_at, pairK_eq_at]
  exact pt_sum V u W w hV hu cd F hcdd hFd z.ofWithMetric

set_option maxHeartbeats 1600000 in
theorem key_inner (O : SolvOps D)
    (T₁ : HVF D.toSevenManifold 0 →L[ℝ] HF D.toSevenManifold 0 0)
    (T₂ : HF D.toSevenManifold 0 0 →L[ℝ] HF D.toSevenManifold 0 0)
    (hT₁ : ∀ V, SmoothVF D.toSevenManifold V →
      T₁ (smV _ 0 V) = smH _ 0 0 (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from fun x => rho1L D x (V x)))
    (hT₂ : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      T₂ (smH _ 0 0 w) = smH _ 0 0 (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from fun x => rho2L D x (w x)))
    (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ)
    (W : (x : D.M) → TangentSpace 𝓘₇ x) (w : D.M → ℝ)
    (hV : SmoothVF D.toSevenManifold V) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u)
    (hW : SmoothVF D.toSevenManifold W) (hw : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ w) :
    ⟪iotaX D (smV _ 1 W, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ w)),
      Qc O (-4) (by norm_num) 0 (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) -
        kappaC D T₁ T₂ (iotaX D (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)))⟫ =
      ∫ z, siaI D (nF D W w) (muGen D.φ V u) z.ofWithMetric ∂Models.normVol D := by
  have hu' : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    (TauCeti.isSmoothForm_ofFunction_iff).2 hu
  have hw' : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.ofFunction 𝓘₇ w) :=
    (TauCeti.isSmoothForm_ofFunction_iff).2 hw
  have hcd : TauCeti.IsSmoothForm 𝓘₇ ∞
      (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V))) := GrpC.dstar_smooth_aux V hV
  have hF1 := rho1L_smooth D V hV
  have hF2 := rho2L_smooth D _ hu'
  have hF : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from
      fun x => rho1L D x (V x) + rho2L D x (TauCeti.RoughForm.ofFunction 𝓘₇ u x)) := hF1.add hF2
  generalize hcdd : (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)) :
    TauCeti.RoughForm 𝓘₇ D.M ℝ 0) = cd at hcd
  generalize hFd : (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from
      fun x => rho1L D x (V x) + rho2L D x (TauCeti.RoughForm.ofFunction 𝓘₇ u x)) = F at hF
  have hS2 : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from
      fun x => (-4 : ℝ) • cd x + (1 : ℝ) • F x) := (hcd.smul (-4 : ℝ)).add (hF.smul (1 : ℝ))
  have hfl := slv_isSmoothForm_flatφ D W hW
  have hdi := GrpC.diracS_smooth_aux (D := D) 0 V u hV hu
  have hQ : Qc O (-4) (by norm_num) 0
      (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm (smL D 1 (diracS D 0 V u),
        (-4 : ℝ) • smL D 0 cd) := by
    show eTc D (-4) _ (O.dirac 0 _) = _
    rw [O.dirac_sm 0 V u hV hu, eTc_apply, ← hcdd]
  have hX : toL2 D 0 (T₁ (sharpCLM D 0 ((toL2 D 1).symm (smL D 1 (flatφ D.φ V)))) +
      T₂ ((toL2 D 0).symm (smL D 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u)))) = smL D 0 F := by
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
      sharpCLM_sm D 0 V hV, hT₁ V hV, hT₂ _ hu', ← hFd,
      ← SolvOpsAux.smH_add D.toSevenManifold 0 _ _ hF1 hF2]
    rfl
  rw [iotaX_sm W w hW hw, iotaX_sm V u hV hu, hQ, kappaC_apply, hX, sub_symm_aux, inner_symm_aux,
    sub_zero]
  have hS : (-4 : ℝ) • smL D 0 cd - -(smL D 0 F) =
      smL D 0 (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from fun x => (-4 : ℝ) • cd x + (1 : ℝ) • F x) := by
    unfold smL
    rw [SolvOpsAux.smH_lin D.toSevenManifold 0 (-4 : ℝ) 1 _ _ hcd hF, map_add, map_smul, map_smul,
      one_smul, sub_neg_eq_add]
  rw [hS, inner_smL D _ _ hfl hdi, inner_smL D _ _ hw' hS2]
  rw [← integral_add (pairK_integrable D _ _ hfl hdi) (pairK_integrable D _ _ hw' hS2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact pt_sum_pairK V u W w hV hu cd F hcdd hFd z

/-- A symmetric continuous form that is symmetric on a dense set is symmetric. -/
theorem sym_of_dense {X : Type*} [TopologicalSpace X] (S : Set X) (hS : closure S = Set.univ)
    (B : X → X → ℝ) (h1 : Continuous (fun p : X × X => B p.1 p.2))
    (h2 : Continuous (fun p : X × X => B p.2 p.1))
    (h : ∀ x ∈ S, ∀ y ∈ S, B x y = B y x) : ∀ x y, B x y = B y x := by
  have hcl : IsClosed {p : X × X | B p.1 p.2 = B p.2 p.1} := isClosed_eq h1 h2
  have hdense : closure (S ×ˢ S) = Set.univ := by rw [closure_prod_eq, hS, Set.univ_prod_univ]
  intro x y
  have hxy : (x, y) ∈ closure (S ×ˢ S) := by rw [hdense]; trivial
  exact closure_minimal (fun p (hp : p ∈ S ×ˢ S) => h p.1 hp.1 p.2 hp.2) hcl hxy

set_option maxHeartbeats 1600000 in
/-- **`SymStmt`**: the symmetry statement of `index_nonneg_dirac1`, with `cc = -4`. -/
theorem symStmt : SymStmt := by
  intro D O
  obtain ⟨T₁, hT₁⟩ := exists_T1 D
  obtain ⟨T₂, hT₂⟩ := exists_T2 D
  have hcc : (-4 : ℝ) ≠ 0 := by norm_num
  refine ⟨-4, hcc, kappaC D T₁ T₂, ?_⟩
  let A : Set (HVF D.toSevenManifold 1) := {x | ∃ V, SmoothVF D.toSevenManifold V ∧
    smV D.toSevenManifold 1 V = x}
  let Bf : Set (HF D.toSevenManifold 0 1) := {x | ∃ f : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f ∧
    smH D.toSevenManifold 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ f) = x}
  have hA : closure A = Set.univ := Set.eq_univ_of_forall fun v => smV_dense D.toSevenManifold 1 v
  have hB : closure Bf = Set.univ := Set.eq_univ_of_forall fun v => smFun_dense D.toSevenManifold 1 v
  have hAB : closure (A ×ˢ Bf) = Set.univ := by
    rw [closure_prod_eq, hA, hB, Set.univ_prod_univ]
  refine sym_of_dense (A ×ˢ Bf) hAB
    (fun x y => ⟪iotaX D y, Qc O (-4) hcc 0 x - kappaC D T₁ T₂ (iotaX D x)⟫) ?_ ?_ ?_
  · exact ((iotaX D).continuous.comp continuous_snd).inner
      (((Qc O (-4) hcc 0).continuous.comp continuous_fst).sub
        ((kappaC D T₁ T₂).continuous.comp ((iotaX D).continuous.comp continuous_fst)))
  · exact ((iotaX D).continuous.comp continuous_fst).inner
      (((Qc O (-4) hcc 0).continuous.comp continuous_snd).sub
        ((kappaC D T₁ T₂).continuous.comp ((iotaX D).continuous.comp continuous_snd)))
  · rintro ⟨a, b⟩ ⟨⟨V, hV, rfl⟩, ⟨u, hu, rfl⟩⟩ ⟨a', b'⟩ ⟨⟨W, hW, rfl⟩, ⟨w, hw, rfl⟩⟩
    show ⟪iotaX D (smV _ 1 W, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ w)),
        Qc O (-4) hcc 0 (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) -
          kappaC D T₁ T₂ (iotaX D (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)))⟫ =
        ⟪iotaX D (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)),
        Qc O (-4) hcc 0 (smV _ 1 W, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ w)) -
          kappaC D T₁ T₂ (iotaX D (smV _ 1 W, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ w)))⟫
    rw [key_inner O T₁ T₂ hT₁ hT₂ V u W w hV hu hW hw, key_inner O T₁ T₂ hT₁ hT₂ W w V u hW hw hV hu]
    rw [muGen_eq_mextDeriv_nF, muGen_eq_mextDeriv_nF]
    exact SolvJetAux.ps_stokes_pair D (nF D W w) (nF D V u)
      ((nF_smooth D W hW w hw).of_le (by simp)) ((nF_smooth D V hV u hu).of_le (by simp))

end DiracSym
end Existence
end EinsteinSmallDiameter
