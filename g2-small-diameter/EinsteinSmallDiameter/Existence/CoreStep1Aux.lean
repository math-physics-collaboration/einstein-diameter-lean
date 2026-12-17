import EinsteinSmallDiameter.Existence.CoreVector
import EinsteinSmallDiameter.Existence.CoreFrame

/-!
# Helper lemmas for `CoreStep1.lean` (smoothness and closedness of `φ_N`, `ψ_N`, smoothness of
the projections of `ℝ³ × Y`)
-/

open scoped ContDiff Manifold Topology
open Set
namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1Aux
open Construction
local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem core_contMDiff_iff (AH : AtiyahHitchinData) {X : Type*} [TopologicalSpace X]
    {H'' : Type*} [TopologicalSpace H''] {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {I'' : ModelWithCorners ℝ E'' H''} [ChartedSpace H'' X] (f : X → E3 × AH.Y) :
    ContMDiff I'' 𝓘₇ ∞ f ↔ ContMDiff I'' ((𝓘(ℝ, E3)).prod 𝓘₄) ∞ f := by
  let Φ : ModelProd E3 E4 ≃ₘ^∞⟮𝓘(ℝ, E3).prod 𝓘(ℝ, E4), 𝓘(ℝ, E7)⟯ E7 :=
    { toEquiv := e37.toEquiv
      contMDiff_toFun := by
        have h : ContMDiff 𝓘(ℝ, E3 × E4) 𝓘(ℝ, E7) ∞ e37 := e37.contDiff.contMDiff
        rw [← modelWithCornersSelf_prod]
        exact h
      contMDiff_invFun := by
        have h : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E3 × E4) ∞ e37.symm := e37.symm.contDiff.contMDiff
        rw [← modelWithCornersSelf_prod]
        exact h }
  have hE : chartedSpace_E34 =
      (Φ.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)) := by
    have : (e37.toHomeomorph.isOpenEmbedding : Topology.IsOpenEmbedding (e37 : E3 × E4 → E7)).toOpenPartialHomeomorph _ = Φ.toHomeomorph.toOpenPartialHomeomorph := by
      refine OpenPartialHomeomorph.ext _ _ (fun x => rfl) (fun x => ?_) rfl
      obtain ⟨y, rfl⟩ := e37.toHomeomorph.surjective x
      rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact (e37.toHomeomorph.symm_apply_apply y).symm
    unfold chartedSpace_E34 Topology.IsOpenEmbedding.singletonChartedSpace
    congr 1
  have h := Φ.contMDiff_chartedSpaceComp_iff (I'' := I'') (X := X) (M := E3 × AH.Y) (f := f)
  unfold coreChartedSpace
  rw [hE]
  exact h

theorem contMDiff_idN (Y : CoreY) :
    ContMDiff 𝓘₇ ((𝓘(ℝ, E3)).prod 𝓘₄) ∞ (id : E3 × Y.ah.Y → E3 × Y.ah.Y) :=
  (core_contMDiff_iff Y.ah (I'' := 𝓘₇) (f := (id : E3 × Y.ah.Y → E3 × Y.ah.Y))).1 contMDiff_id

theorem contMDiff_sndN (Y : CoreY) : ContMDiff 𝓘₇ 𝓘₄ ∞ (Prod.snd : E3 × Y.ah.Y → Y.ah.Y) :=
  contMDiff_snd.comp (contMDiff_idN Y)

theorem contMDiff_coordN (Y : CoreY) (i : Fin 3) :
    ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ (fun q : E3 × Y.ah.Y => q.1 i) :=
  ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contMDiff).comp (contMDiff_fst.comp (contMDiff_idN Y))

variable (Y : CoreY)

theorem dxN_smooth (i : Fin 3) : TauCeti.IsSmoothForm 𝓘₇ ∞ (dxN Y i) := by
  unfold dxN
  exact TauCeti.isSmoothForm_mextDeriv (p := ∞) (TauCeti.isSmoothForm_ofFunction_iff.mpr (contMDiff_coordN Y i)) (by simp)

theorem WN_smooth (i : Fin 3) : TauCeti.IsSmoothForm 𝓘₇ ∞ (WN Y i) := by
  unfold WN
  exact TauCeti.IsSmoothForm.mpullback (m := ∞) (Y.ah.W i).isSmoothForm (by simpa using contMDiff_sndN Y)

theorem dxN_closed (i : Fin 3) : TauCeti.mextDeriv (dxN Y i) = 0 := by
  unfold dxN
  exact TauCeti.mextDeriv_mextDeriv_ofFunction ((contMDiff_coordN Y i).of_le (by simp))

theorem WN_closed (i : Fin 3) : TauCeti.mextDeriv (WN Y i) = 0 := by
  unfold WN
  refine TauCeti.IsSmoothForm.mextDeriv_mpullback_eq_zero ((Y.ah.W i).isSmoothForm.of_le (by simp)) ?_ ?_
  · have := Y.ah.W_closed i
    simpa using congrArg Subtype.val this
  · exact (contMDiff_sndN Y).of_le (by simp)


/-- `φ_N` as an expression in rough forms. -/
theorem phiN_eq_rough :
    phiN Y = ((TauCeti.RoughForm.wedge (TauCeti.RoughForm.wedge (dxN Y 0) (dxN Y 1)) (dxN Y 2) :
        TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) +
      ∑ i, (TauCeti.RoughForm.wedge (dxN Y i) (WN Y i) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3)) := by
  funext p
  simp only [phiN, Pi.add_apply, Finset.sum_apply]
  rfl

theorem phiN_smooth' : TauCeti.IsSmoothForm 𝓘₇ ∞ (phiN Y) := by
  rw [phiN_eq_rough]
  refine TauCeti.IsSmoothForm.add (((dxN_smooth Y 0).wedge (dxN_smooth Y 1)).wedge (dxN_smooth Y 2)) ?_
  exact TauCeti.IsSmoothForm.sum _ _ fun i _ => (dxN_smooth Y i).wedge (WN_smooth Y i)


theorem mextDeriv_add_smooth {k : ℕ} {a b : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (ha : TauCeti.IsSmoothForm 𝓘₇ ∞ a) (hb : TauCeti.IsSmoothForm 𝓘₇ ∞ b) (x : E3 × Y.ah.Y) :
    atPoint (k := k + 1) (TauCeti.mextDeriv (fun y => a y + b y)) x =
      atPoint (k := k + 1) (TauCeti.mextDeriv a) x + atPoint (k := k + 1) (TauCeti.mextDeriv b) x := by
  have hd1 := ((ha.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
  have hd2 := ((hb.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
  exact TauCeti.mextDeriv_add (φ := a) (η := b) (x := x) hd1 hd2

theorem mextDeriv_wedge_closed {k l : ℕ} {a : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    {b : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ l}
    (ha : TauCeti.IsSmoothForm 𝓘₇ ∞ a) (hb : TauCeti.IsSmoothForm 𝓘₇ ∞ b)
    (hda : TauCeti.mextDeriv a = 0) (hdb : TauCeti.mextDeriv b = 0) (x : E3 × Y.ah.Y) :
    atPoint (k := k + l + 1) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge a b)) x = 0 := by
  ext v
  have := TauCeti.SmoothForm.mextDeriv_wedge_apply (I := 𝓘₇) (⟨a, TauCeti.IsSmoothForm.mem_smoothBundleForms ha⟩ : TauCeti.SmoothForm 𝓘₇ (E3 × Y.ah.Y) ℝ k)
    (⟨b, TauCeti.IsSmoothForm.mem_smoothBundleForms hb⟩ : TauCeti.SmoothForm 𝓘₇ (E3 × Y.ah.Y) ℝ l) x v
  simp only at this
  show TauCeti.mextDeriv (TauCeti.RoughForm.wedge a b) x v = 0
  rw [this, hda, hdb]
  simp


theorem dx_wedge_closed (i j : Fin 3) :
    TauCeti.mextDeriv (TauCeti.RoughForm.wedge (dxN Y i) (dxN Y j) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 2) = 0 := by
  funext x
  exact mextDeriv_wedge_closed Y (dxN_smooth Y i) (dxN_smooth Y j) (dxN_closed Y i) (dxN_closed Y j) x

theorem phiN_closed' (p : E3 × Y.ah.Y) :
    atPoint (k := 4) (TauCeti.mextDeriv (phiN Y)) p = 0 := by
  rw [phiN_eq_rough, Fin.sum_univ_three]
  have h01 := (dxN_smooth Y 0).wedge (dxN_smooth Y 1)
  have hs : ∀ i, TauCeti.IsSmoothForm 𝓘₇ ∞
      (TauCeti.RoughForm.wedge (dxN Y i) (WN Y i) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) :=
    fun i => (dxN_smooth Y i).wedge (WN_smooth Y i)
  have e0 : atPoint (k := 4) (TauCeti.mextDeriv
      (TauCeti.RoughForm.wedge (TauCeti.RoughForm.wedge (dxN Y 0) (dxN Y 1)) (dxN Y 2) :
        TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3)) p = 0 :=
    mextDeriv_wedge_closed Y h01 (dxN_smooth Y 2) (dx_wedge_closed Y 0 1) (dxN_closed Y 2) p
  have ei : ∀ i, atPoint (k := 4) (TauCeti.mextDeriv
      (TauCeti.RoughForm.wedge (dxN Y i) (WN Y i) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3)) p = 0 :=
    fun i => mextDeriv_wedge_closed Y (dxN_smooth Y i) (WN_smooth Y i) (dxN_closed Y i) (WN_closed Y i) p
  have hsum : ∀ (a b : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3), TauCeti.IsSmoothForm 𝓘₇ ∞ a →
      TauCeti.IsSmoothForm 𝓘₇ ∞ b →
      atPoint (k := 4) (TauCeti.mextDeriv (a + b)) p =
        atPoint (k := 4) (TauCeti.mextDeriv a) p + atPoint (k := 4) (TauCeti.mextDeriv b) p :=
    fun a b ha hb => mextDeriv_add_smooth (k := 3) Y ha hb p
  have s12 := (hs 0).add (hs 1)
  have s123 := ((hs 0).add (hs 1)).add (hs 2)
  have hA : TauCeti.IsSmoothForm 𝓘₇ ∞
      (TauCeti.RoughForm.wedge (TauCeti.RoughForm.wedge (dxN Y 0) (dxN Y 1)) (dxN Y 2) :
        TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) := (h01.wedge (dxN_smooth Y 2))
  rw [hsum _ _ hA s123, hsum _ _ s12 (hs 2), hsum _ _ (hs 0) (hs 1), e0, ei, ei, ei]
  simp

end CoreStep1Aux
end Existence
end EinsteinSmallDiameter
