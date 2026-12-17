import EinsteinSmallDiameter.Existence.SolvInstStepsSplitAux4
import EinsteinSmallDiameter.Existence.SolvInstOpsAux4
import EinsteinSmallDiameter.Existence.SolvInstJet
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.BesselPotential

/-!
# Helpers (5): `exists_Pg`

`η ↦ P(𝔤W)` and `d P(𝔤W)` are first order in `W` (`P(L_Wφ) = d(ι_W T₁) + ι_W dT₁`), so
`H² → H¹ ⊂ L²` compactly.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpF

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

open SolvOpsAux

variable {D : G2Datum} (O : SolvOps D)

/-- `𝔤V` of a smooth vector field is a smooth form. -/
theorem gaugeMap_smooth_f (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (D.gaugeMap Z) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨_, -, -, hmem⟩ := isWeakOp_gaugeMap D o
  exact (mem_SmF_iff _).1 (hmem _ ((mem_SmVF_iff Z).2 hZ)).1

/-- `d(P 𝔤V) = d(ι_V dT₁)` for smooth `V`. -/
theorem dP_gaugeMap_eq (V : (x : D.M) → TangentSpace 𝓘₇ x) (hV : SmoothVF D.toSevenManifold V) :
    TauCeti.mextDeriv (D.P (D.gaugeMap V)) =
      TauCeti.mextDeriv (fun x => intL D (TauCeti.mextDeriv D.T₁) x (V x)) := by
  have hT := sdo_T₁_smooth D
  have h1 : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 3 from
      fun x => intL D D.T₁ x (V x)) := hT.interior hV
  have h2 : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 4 from
      fun x => intL D (TauCeti.mextDeriv D.T₁) x (V x)) :=
    (isSmoothForm_mextDeriv' (D := D.toSevenManifold) hT).interior hV
  have hA1 : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.mextDeriv (show TauCeti.RoughForm 𝓘₇ D.M ℝ 3 from
      fun x => intL D D.T₁ x (V x))) :=
    TauCeti.isSmoothForm_mextDeriv (p := ∞) (n := 1) h1 (by simp)
  have hB1 : TauCeti.IsSmoothForm 𝓘₇ 1 (show TauCeti.RoughForm 𝓘₇ D.M ℝ 4 from
      fun x => intL D (TauCeti.mextDeriv D.T₁) x (V x)) := h2.of_le (by simp)
  have e : D.P (D.gaugeMap V) = TauCeti.mextDeriv (show TauCeti.RoughForm 𝓘₇ D.M ℝ 3 from
      fun x => intL D D.T₁ x (V x)) + (show TauCeti.RoughForm 𝓘₇ D.M ℝ 4 from
      fun x => intL D (TauCeti.mextDeriv D.T₁) x (V x)) :=
    (P_gaugeMap D V hV).trans rfl
  have h0 : TauCeti.mextDeriv (TauCeti.mextDeriv (show TauCeti.RoughForm 𝓘₇ D.M ℝ 3 from
      fun x => intL D D.T₁ x (V x))) = 0 :=
    TauCeti.mextDeriv_mextDeriv _ (h1.of_le (by simp))
  rw [e, TauCeti.IsSmoothForm.mextDeriv_add hA1 hB1, h0, zero_add]
  rfl

/-- Weak form of `V ↦ P(𝔤V)`, order `1`. -/
theorem isWeakOp_Pg4 (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    IsWeakOp 7 (CoordinateSpace 7) (FormFibre 4) (SmVF D.toSevenManifold) (SmF D.toSevenManifold 4)
      (((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) (fun V => D.P (D.gaugeMap V)) := by
  have hT := sdo_T₁_smooth D
  have h1 := (isWeakOp_pt (smoothHom_intL D D.T₁ hT)).comp
    (isWeakOp_d (D := D.toSevenManifold) o (k := 3) (by norm_num))
  have h2 := (isWeakOp_pt (smoothHom_intL D (TauCeti.mextDeriv D.T₁)
    (isSmoothForm_mextDeriv' (D := D.toSevenManifold) hT))).mono
    (r' := ((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) (by norm_num)
  have hsum := IsWeakOp.add smF_locInt smF_add h1 h2
  refine hsum.congr fun V hV => ?_
  funext x
  exact (congrFun (P_gaugeMap D (fun y => show TangentSpace 𝓘₇ y from V y)
    ((mem_SmVF_iff V).1 hV)) x).symm

/-- Weak form of `V ↦ d P(𝔤V)`, order `1`. -/
theorem isWeakOp_Pg5 (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    IsWeakOp 7 (CoordinateSpace 7) (FormFibre 5) (SmVF D.toSevenManifold) (SmF D.toSevenManifold 5)
      (((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) (fun V => TauCeti.mextDeriv (D.P (D.gaugeMap V))) := by
  have hT := sdo_T₁_smooth D
  have h1 := (isWeakOp_pt (smoothHom_intL D (TauCeti.mextDeriv D.T₁)
    (isSmoothForm_mextDeriv' (D := D.toSevenManifold) hT))).comp
    (isWeakOp_d (D := D.toSevenManifold) o (k := 4) (by norm_num))
  refine h1.congr fun V hV => ?_
  funext x
  exact (congrFun (dP_gaugeMap_eq V ((mem_SmVF_iff V).1 hV)) x).symm


/-- `P ∘ 𝔤` and `dP ∘ 𝔤` extend to `H²(TM) → 𝒴`, compactly (`exists_Pg`). -/
theorem exists_Pg_aux : ∃ Pg : HVF D.toSevenManifold 2 →L[ℝ] YH O, IsCompactOperator Pg ∧
    ∀ W, (YH.val O (Pg W)).fst = O.P (O.gmap2 W) ∧ (YH.val O (Pg W)).snd = O.dP (O.gmap2 W) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨T4, hT4⟩ := exists_clm_vec (isWeakOp_Pg4 (D := D) o) (s := 2) (s' := 1) (by norm_num)
  obtain ⟨T5, hT5⟩ := exists_clm_vec (isWeakOp_Pg5 (D := D) o) (s := 2) (s' := 1) (by norm_num)
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  let F : HVF D.toSevenManifold 2 →L[ℝ] HF D.toSevenManifold 4 0 :=
    ((formSCP D.toSevenManifold 4).inclusion h01).comp T4
  let G : HVF D.toSevenManifold 2 →L[ℝ] HF D.toSevenManifold 5 0 :=
    ((formSCP D.toSevenManifold 5).inclusion h01).comp T5
  have hFc : IsCompactOperator F :=
    ((formSCP D.toSevenManifold 4).isCompactOperator_inclusion (by norm_num)).comp_clm T4
  have hGc : IsCompactOperator G :=
    ((formSCP D.toSevenManifold 5).isCompactOperator_inclusion (by norm_num)).comp_clm T5
  have hF : ∀ W, F W = O.P (O.gmap2 W) := by
    intro W
    have hcl : IsClosed {W | F W = O.P (O.gmap2 W)} :=
      isClosed_eq F.continuous (O.P.continuous.comp O.gmap2.continuous)
    refine closure_minimal ?_ hcl (smV_dense D.toSevenManifold 2 W)
    rintro _ ⟨V, hV, rfl⟩
    have hg := gaugeMap_smooth_f V hV
    have hP := isSmoothForm_P (D := D) (D.gaugeMap V) hg
    show ((formSCP D.toSevenManifold 4).inclusion h01) (T4 (smV _ 2 V)) =
      O.P (O.gmap2 (smV _ 2 V))
    rw [hT4 V hV, O.gmap2_sm V hV, O.P_sm _ hg]
    exact smH_incl h01 _ hP
  have hG : ∀ W, G W = O.dP (O.gmap2 W) := by
    intro W
    have hcl : IsClosed {W | G W = O.dP (O.gmap2 W)} :=
      isClosed_eq G.continuous (O.dP.continuous.comp O.gmap2.continuous)
    refine closure_minimal ?_ hcl (smV_dense D.toSevenManifold 2 W)
    rintro _ ⟨V, hV, rfl⟩
    have hg := gaugeMap_smooth_f V hV
    have hP := isSmoothForm_P (D := D) (D.gaugeMap V) hg
    have hdP := isSmoothForm_mextDeriv' (D := D.toSevenManifold) hP
    show ((formSCP D.toSevenManifold 5).inclusion h01) (T5 (smV _ 2 V)) =
      O.dP (O.gmap2 (smV _ 2 V))
    rw [hT5 V hV, O.gmap2_sm V hV, O.dP_sm _ hg]
    exact smH_incl h01 _ hdP
  have hd : ∀ W, O.d4 (F W) = incl5 (G W) := fun W => by
    rw [hF, hG]; exact d4_P O _
  let L : HVF D.toSevenManifold 2 →L[ℝ] WithLp 2 (HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp (F.prod G)
  have hm : ∀ z, L z ∈ YS O := fun z => hd z
  let Y : HVF D.toSevenManifold 2 →L[ℝ] YS O := L.codRestrict (YS O) hm
  have hLc : IsCompactOperator L := by
    obtain ⟨K1, hK1, hn1⟩ := hFc
    obtain ⟨K2, hK2, hn2⟩ := hGc
    have hFG : IsCompactOperator (F.prod G) :=
      ⟨K1 ×ˢ K2, hK1.prod hK2, Filter.inter_mem hn1 hn2⟩
    exact hFG.continuous_comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous
  have hYc : IsCompactOperator Y := hLc.codRestrict hm (isClosed_YS O)
  refine ⟨Y, hYc, fun W => ?_⟩
  exact ⟨(show (YH.val O (Y W)).fst = F W from rfl).trans (hF W),
    (show (YH.val O (Y W)).snd = G W from rfl).trans (hG W)⟩

end GrpF
end Existence
end EinsteinSmallDiameter
