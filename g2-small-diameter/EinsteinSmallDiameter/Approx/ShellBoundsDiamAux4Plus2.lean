import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux4Plus
import EinsteinSmallDiameter.Approx.PointRefChartsBase
import EinsteinSmallDiameter.Approx.VerifyAuxK3
import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux2
import EinsteinSmallDiameter.Approx.BulkTorsionAux

/-!
# `prod_coframe_band'`: differential-geometric pieces

`endProd_mfderiv` (differential of `(n,z) ↦ (n, endMap z)` into `ℝ³ × Y`), `coframeSq_deck` (deck invariance of the bulk
coframe form), `deck_diff` (two lifts differ to first order by a deck element), `bridge` (`coframeSq` of `d lift` in the end
coordinates: `lift_theta`, `lift_proj`, `bt_eC_apply`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set

namespace EinsteinSmallDiameter
namespace Approx
namespace PcbPlus

open Construction Existence Nil AHEndModel
open Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- the end map product `(n, z) ↦ (n, endMap z)` as a map into `ℝ³ × Y`. -/
noncomputable def endProd (AH : AtiyahHitchinData) (x : E3 × C2) : E3 × AH.Y := (x.1, AH.endMap x.2)

theorem endProd_contMDiffAt (AH : AtiyahHitchinData) (x : E3 × C2) (hx : AH.R₁ < sqNorm x.2) :
    ContMDiffAt 𝓘(ℝ, E3 × C2) 𝓘₇ ∞ (endProd AH) x := by
  rw [core_contMDiffAt_iff']
  have h1 : ContMDiffAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E3) ∞ (fun v : E3 × C2 ↦ v.1) x :=
    (contDiff_fst.contDiffAt).contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, E3 × C2) 𝓘₄ ∞ (fun v : E3 × C2 ↦ AH.endMap v.2) x :=
    (endMap_contMDiffAt' AH hx).comp x (contDiff_snd.contDiffAt.contMDiffAt)
  exact h1.prodMk h2

theorem endProd_mfderiv (AH : AtiyahHitchinData) (x : E3 × C2) (hx : AH.R₁ < sqNorm x.2) (u : E3 × C2) :
    mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (endProd AH) x u =
      e37 (u.1, mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap x.2 u.2) := by
  set M : C2 →L[ℝ] E4 := mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap x.2 with hM
  set Φ : E3 × C2 → E3 × AH.Y := endProd AH with hΦ
  have hsm : MDifferentiableAt 𝓘(ℝ, C2) 𝓘₄ AH.endMap x.2 :=
    (endMap_contMDiffAt' AH hx).mdifferentiableAt (by simp)
  have hcont : ContinuousAt Φ x := (endProd_contMDiffAt AH x hx).continuousAt
  have hMd : HasFDerivAt (fun v : C2 => chartAt E4 (AH.endMap x.2) (AH.endMap v)) M x.2 := by
    have h := hsm.hasMFDerivAt
    obtain ⟨-, h2⟩ := h
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, extChartAt, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, id_eq] at h2
    exact h2
  have hq := extChartAt_comp (I := 𝓘₇) (H' := ModelProd E3 E4) (M' := E3 × AH.Y) (H := E7) (Φ x)
  have hw : ∀ z : E3 × C2, writtenInExtChartAt 𝓘(ℝ, E3 × C2) 𝓘₇ x Φ z =
      e37 (z.1, chartAt E4 (AH.endMap x.2) (AH.endMap z.2)) := by
    intro z
    simp only [writtenInExtChartAt, Function.comp]
    rw [hq]
    simp [hΦ, endProd, chartedSpace_E34, Topology.IsOpenEmbedding.singletonChartedSpace,
      extChartAt_model_space_eq_id]
  let L : E3 × C2 →L[ℝ] E7 := (e37 : E3 × E4 →L[ℝ] E7).comp ((ContinuousLinearMap.fst ℝ E3 C2).prod (M.comp (ContinuousLinearMap.snd ℝ E3 C2)))
  have hL : HasFDerivAt (fun z : E3 × C2 => e37 (z.1, chartAt E4 (AH.endMap x.2) (AH.endMap z.2))) L x := by
    have h1 : HasFDerivAt (fun z : E3 × C2 => (z.1, chartAt E4 (AH.endMap x.2) (AH.endMap z.2)))
        ((ContinuousLinearMap.fst ℝ E3 C2).prod (M.comp (ContinuousLinearMap.snd ℝ E3 C2))) x :=
      (hasFDerivAt_fst).prodMk (hMd.comp x hasFDerivAt_snd)
    exact (e37 : E3 × E4 →L[ℝ] E7).hasFDerivAt.comp x h1
  have hmf : HasMFDerivAt 𝓘(ℝ, E3 × C2) 𝓘₇ Φ x L := by
    refine ⟨hcont, ?_⟩
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
    have : writtenInExtChartAt 𝓘(ℝ, E3 × C2) 𝓘₇ x Φ =
        fun z : E3 × C2 => e37 (z.1, chartAt E4 (AH.endMap x.2) (AH.endMap z.2)) := funext hw
    rw [this]
    exact hL
  rw [hmf.mfderiv]
  rfl


/-- the bulk coframe quadratic form is invariant under the deck group. -/
theorem coframeSq_deck (I : ConstructionInput) (g : Pihat) (p : BulkCover I.D) (v : E7) :
    coframeSq (g • p) (mfderiv 𝓘₇ 𝓘₇ (fun p : BulkCover I.D => g • p) p v) = coframeSq p v := by
  obtain ⟨s, hs, hr⟩ := pihat_etaSigns g.2
  obtain ⟨h1, h2, -⟩ := hr
  have hth := ktheta_pull I.D g
  have hco := fun i => kcoframe_pull I.D g (s := s) hs i
  have ht : (Existence.atPoint (thetaCover I.D).val (g • p)) ![mfderiv 𝓘₇ 𝓘₇ (fun p : BulkCover I.D => g • p) p v] =
      (((wPihat g : ℤˣ) : ℤ) : ℝ) * (Existence.atPoint (thetaCover I.D).val p) ![v] := by
    have := TauCeti.mpullback_apply_one (I := 𝓘₇) (I' := 𝓘₇) (fun p : BulkCover I.D => g • p) (thetaCover I.D).val p v
    rw [hth] at this
    exact this.symm.trans (by simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]; rfl)
  have he : ∀ i : Fin 6, eC i (g • p) ![mfderiv 𝓘₇ 𝓘₇ (fun p : BulkCover I.D => g • p) p v] =
      s i * eC i p ![v] := by
    intro i
    have := TauCeti.mpullback_apply_one (I := 𝓘₇) (I' := 𝓘₇) (fun p : BulkCover I.D => g • p) (coframeCover I.D i) p v
    rw [hco i] at this
    exact this.symm.trans (by simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, eC]; rfl)
  unfold coframeSq
  rw [ht]
  simp only [he, mul_pow]
  have hs1 : ∀ i, s i ^ 2 = 1 := fun i => by rcases h1 i with h | h <;> rw [h] <;> norm_num
  have hw1 : ((((wPihat g : ℤˣ) : ℤ) : ℝ)) ^ 2 = 1 := by rcases h2 with h | h <;> rw [h] <;> norm_num
  simp only [hs1, hw1, one_mul]


/-- Deck independence, infinitesimally: two maps into the bulk cover with the same image in the bulk differ
(at the base point, and to first order) by a deck transformation. -/
theorem deck_diff (I : ConstructionInput) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (G Pp : E' → BulkCover I.D) (x₀ : E')
    (hG : MDifferentiableAt 𝓘(ℝ, E') 𝓘₇ G x₀) (hP : MDifferentiableAt 𝓘(ℝ, E') 𝓘₇ Pp x₀)
    (heq : (fun x => (Quotient.mk _ (G x) : Bulk I.D)) =ᶠ[nhds x₀] fun x => Quotient.mk _ (Pp x)) :
    ∃ g : Pihat, G x₀ = g • Pp x₀ ∧ ∀ u : E', mfderiv 𝓘(ℝ, E') 𝓘₇ G x₀ u =
      mfderiv 𝓘₇ 𝓘₇ (fun p : BulkCover I.D => g • p) (Pp x₀) (mfderiv 𝓘(ℝ, E') 𝓘₇ Pp x₀ u) := by
  have h0 : (Quotient.mk _ (G x₀) : Bulk I.D) = Quotient.mk _ (Pp x₀) := heq.self_of_nhds
  obtain ⟨g, hg⟩ := (MulAction.orbitRel_apply).1 (Quotient.exact h0)
  refine ⟨g, hg.symm, fun u => ?_⟩
  have hπ : IsLocalDiffeomorph 𝓘₇ 𝓘₇ ∞ (Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D))) :=
    TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘₇) (n := ∞) (G := Pihat) (M := BulkCover I.D)
  have hπd : ∀ x, MDifferentiableAt 𝓘₇ 𝓘₇ (Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D))) x :=
    fun x => (hπ x).mdifferentiableAt (by simp)
  have hcomp1 := mfderiv_comp x₀ (hπd (G x₀)) hG
  have hcomp2 := mfderiv_comp x₀ (hπd (Pp x₀)) hP
  have hev := heq.mfderiv_eq (I := 𝓘(ℝ, E')) (I' := 𝓘₇)
  have hinv := (hπ (g • Pp x₀)).isInvertible_mfderiv (by simp)
  have hsm : MDifferentiableAt 𝓘₇ 𝓘₇ (fun p : BulkCover I.D => g • p) (Pp x₀) :=
    (ksmul_mdiff I.D g) (Pp x₀)
  have hdeck : (fun p : BulkCover I.D => (Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D)) (g • p) :
      Bulk I.D)) = Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D)) := by
    funext p
    exact Quotient.sound ⟨g, rfl⟩
  have hcomp3 := mfderiv_comp (Pp x₀) (hπd (g • Pp x₀)) hsm
  have hdd : mfderiv 𝓘₇ 𝓘₇ (fun p : BulkCover I.D => (Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D)) (g • p) :
      Bulk I.D)) (Pp x₀) = mfderiv 𝓘₇ 𝓘₇ (Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D))) (Pp x₀) := by
    rw [hdeck]
  have hyy : ∀ y : BulkCover I.D, g • Pp x₀ = y → ∀ v : E7,
      mfderiv 𝓘₇ 𝓘₇ (Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D))) y v =
      mfderiv 𝓘₇ 𝓘₇ (Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D))) (g • Pp x₀) v := by
    intro y hy; subst hy; intro v; rfl
  have h1 := hyy (G x₀) hg (mfderiv 𝓘(ℝ, E') 𝓘₇ G x₀ u)
  have e1 : mfderiv 𝓘₇ 𝓘₇ (Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D))) (G x₀) (mfderiv 𝓘(ℝ, E') 𝓘₇ G x₀ u) =
      mfderiv 𝓘₇ 𝓘₇ (Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D))) (Pp x₀) (mfderiv 𝓘(ℝ, E') 𝓘₇ Pp x₀ u) := by
    have := congrArg (fun L => L u) (hcomp1.symm.trans (hev.trans hcomp2))
    exact this
  have e2 : mfderiv 𝓘₇ 𝓘₇ (Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D))) (Pp x₀) (mfderiv 𝓘(ℝ, E') 𝓘₇ Pp x₀ u) =
      mfderiv 𝓘₇ 𝓘₇ (Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D))) (g • Pp x₀)
        (mfderiv 𝓘₇ 𝓘₇ (fun p : BulkCover I.D => g • p) (Pp x₀) (mfderiv 𝓘(ℝ, E') 𝓘₇ Pp x₀ u)) := by
    have := congrArg (fun L => L (mfderiv 𝓘(ℝ, E') 𝓘₇ Pp x₀ u)) (hcomp3.symm.trans hdd)
    exact this.symm
  obtain ⟨e, he⟩ := hinv
  have hinj : Function.Injective (mfderiv 𝓘₇ 𝓘₇ (Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D))) (g • Pp x₀)) := by
    rw [← he]; exact e.injective
  exact hinj (h1.symm.trans (e1.trans e2)).symm.symm


theorem mfderiv_toE6_map {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → H) (x : X)
    (hf : DifferentiableAt ℝ (fun y => toE6 (f y)) x) :
    MDifferentiableAt 𝓘(ℝ, X) 𝓘(ℝ, E6) f x ∧
      ∀ u, mfderiv 𝓘(ℝ, X) 𝓘(ℝ, E6) f x u = fderiv ℝ (fun y => toE6 (f y)) x u := by
  have hcont : ContinuousAt f x := by
    have e : f = toE6.symm ∘ (fun y => toE6 (f y)) := by funext y; simp
    rw [e]
    exact (contMDiff_toE6_symm.continuous.continuousAt).comp hf.continuousAt
  have hw : writtenInExtChartAt 𝓘(ℝ, X) 𝓘(ℝ, E6) x f = fun y => toE6 (f y) := by
    funext w
    simp [writtenInExtChartAt, extChartAt_toE6, extChartAt_model_space_eq_id]
  have hmf : HasMFDerivAt 𝓘(ℝ, X) 𝓘(ℝ, E6) f x (fderiv ℝ (fun y => toE6 (f y)) x) := by
    refine ⟨hcont, ?_⟩
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ, hw]
    exact hf.hasFDerivAt
  exact ⟨hmf.mdifferentiableAt, fun u => by rw [hmf.mfderiv]; rfl⟩



theorem isOpen_tubeDom (P : Params) : IsOpen (tubeDom P) := by
  unfold tubeDom
  rw [Set.setOf_and]
  have hs : Continuous (fun q : E3 × C2 => sqNorm q.2) := AHEndAux.sqNorm_cont.comp continuous_snd
  exact (isOpen_lt continuous_const hs).inter (isOpen_lt (continuous_const.mul hs) continuous_const)

end PcbPlus

namespace BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CM Assembly.Potentials
open Construction.PrequantumCert

/-- `npd6C` is differentiable (it is `Φ_F ∘ ι`). -/
theorem pcb_npd6C_diff (P : Params) (Fm : Fam) : Differentiable ℝ (npd6C P Fm) := by
  have hfun : npd6C P Fm = (phiE Fm) ∘ (iotaC P) :=
    funext (npd6C_eq_phiE P Fm)
  have hι : Differentiable ℝ (iotaC P) := by
    have : ContDiff ℝ ∞ (iotaC P) := by
      have hc : ∀ (k : Fin 3), ContDiff ℝ ∞ (fun q : Construction.E3 × Construction.E3 => q.1 k) := fun k =>
        ((EuclideanSpace.proj k : Construction.E3 →L[ℝ] ℝ).contDiff).comp contDiff_fst
      have hd : ∀ (k : Fin 3), ContDiff ℝ ∞ (fun q : Construction.E3 × Construction.E3 => q.2 k) := fun k =>
        ((EuclideanSpace.proj k : Construction.E3 →L[ℝ] ℝ).contDiff).comp contDiff_snd
      rw [iotaC_eq, contDiff_piLp]
      intro i
      fin_cases i <;> simp <;> fun_prop
    exact this.differentiable (by simp)
  rw [hfun]
  exact ((contDiff_phiE Fm).differentiable (by simp)).comp hι

end BulkTorsion

namespace PcbPlus

open Construction Existence Nil AHEndModel

/-- the point map `x ↦ (n, g_s X(z))`. -/
noncomputable def ptMap (P : Params) (x : E3 × C2) : E3 × E3 := (x.1, P.gs • Xt x.2)

theorem ptMap_hasFDerivAt (P : Params) (x : E3 × C2) :
    HasFDerivAt (ptMap P) ((ContinuousLinearMap.fst ℝ E3 C2).prod
      (P.gs • ((fderiv ℝ Xt x.2).comp (ContinuousLinearMap.snd ℝ E3 C2)))) x := by
  have h2 : HasFDerivAt (fun y : E3 × C2 => P.gs • Xt y.2)
      (P.gs • ((fderiv ℝ Xt x.2).comp (ContinuousLinearMap.snd ℝ E3 C2))) x :=
    (((Xt_diff x.2).hasFDerivAt).comp x hasFDerivAt_snd).const_smul P.gs
  exact hasFDerivAt_fst.prodMk h2

theorem fderiv_ptMap (P : Params) (x : E3 × C2) (u : E3 × C2) :
    fderiv ℝ (ptMap P) x u = (u.1, P.gs • fderiv ℝ Xt x.2 u.2) := by
  rw [(ptMap_hasFDerivAt P x).fderiv]
  rfl

/-- **The bridge**: the bulk coframe form of `d lift` at a lifted point, in the end coordinates. -/
theorem bridge (I : ConstructionInput) (Fm : Fam) (x₀ : E3 × C2) (hx : x₀ ∈ tubeDom I.P)
    (p₀ : BulkCover I.D) (hp : p₀.1 = I.N.lift Fm x₀) (u : E3 × C2) :
    coframeSq p₀ (mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (I.N.lift Fm) x₀ u : E7) =
      ∑ c : Fin 6, (Curv.eLin I.P (chartF I.P Fm x₀.1 (I.P.gs • Xt x₀.2)) c
        (fderiv ℝ (Construction.PrequantumCert.npd6C I.P Fm) (x₀.1, I.P.gs • Xt x₀.2)
          (u.1, I.P.gs • fderiv ℝ Xt x₀.2 u.2))) ^ 2 +
      (I.P.gs * theta x₀.2 u.2 + I.N.A Fm (x₀.1, I.P.gs • Xt x₀.2) (u.1, I.P.gs • fderiv ℝ Xt x₀.2 u.2)) ^ 2 := by
  have hnh : tubeDom I.P ∈ nhds x₀ := (isOpen_tubeDom I.P).mem_nhds hx
  have hl : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (I.N.lift Fm) x₀ :=
    ((I.N.lift_smooth Fm).contMDiffAt hnh).mdifferentiableAt (by simp)
  set v : E7 := mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (I.N.lift Fm) x₀ u with hv
  -- the vector identity
  have hprojd : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E6) I.D.proj (I.N.lift Fm x₀) :=
    (I.D.proj_smooth.mdifferentiable (by simp)) _
  have hchain := mfderiv_comp x₀ hprojd hl
  have hKV1 : ∀ y : I.D.P, y = I.N.lift Fm x₀ →
      mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) I.D.proj y v = mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E6) (I.D.proj ∘ I.N.lift Fm) x₀ u := by
    intro y hy; subst hy
    exact (congrArg (fun L => L u) hchain).symm
  have hpm : DifferentiableAt ℝ (fun y : E3 × C2 => toE6 (chartF I.P Fm y.1 (I.P.gs • Xt y.2))) x₀ := by
    have : (fun y : E3 × C2 => toE6 (chartF I.P Fm y.1 (I.P.gs • Xt y.2))) =
        Construction.PrequantumCert.npd6C I.P Fm ∘ ptMap I.P := rfl
    rw [this]
    exact ((BulkTorsion.pcb_npd6C_diff I.P Fm) _).comp x₀ (ptMap_hasFDerivAt I.P x₀).differentiableAt
  obtain ⟨hfm, hff⟩ := mfderiv_toE6_map (fun y : E3 × C2 => chartF I.P Fm y.1 (I.P.gs • Xt y.2)) x₀ hpm
  have hev : (fun y => (((I.D.proj (I.N.lift Fm y) : HcircOpens)) : H)) =ᶠ[nhds x₀]
      fun y : E3 × C2 => chartF I.P Fm y.1 (I.P.gs • Xt y.2) := by
    filter_upwards [hnh] with y hy
    exact I.N.lift_proj Fm y hy
  have hvald : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E6) (I.D.proj ∘ I.N.lift Fm) x₀ :=
    hprojd.comp x₀ hl
  have hcv : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E6) (fun y => (((I.D.proj (I.N.lift Fm y) : HcircOpens)) : H)) x₀ u =
      mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E6) (I.D.proj ∘ I.N.lift Fm) x₀ u := by
    have h1 := mfderiv_comp (I := 𝓘(ℝ, E3 × C2)) (I' := 𝓘(ℝ, E6)) (I'' := 𝓘(ℝ, E6)) x₀
      (g := (Subtype.val : HcircOpens → H)) (f := I.D.proj ∘ I.N.lift Fm)
      ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp)) hvald
    have h2 := congrArg (fun L => L u) h1
    refine h2.trans ?_
    exact TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℝ, E6)) (U := HcircOpens) _ _
  have hKV2 : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E6) (I.D.proj ∘ I.N.lift Fm) x₀ u =
      fderiv ℝ (Construction.PrequantumCert.npd6C I.P Fm) (ptMap I.P x₀) (fderiv ℝ (ptMap I.P) x₀ u) := by
    have hf1 := hfm.hasMFDerivAt.congr_of_eventuallyEq hev
    have hf2 := congrArg (fun L => L u) hf1.mfderiv
    have hcast : ∀ (a b : H) (w : TangentSpace 𝓘(ℝ, E6) a), (tangentSpaceCast 𝓘(ℝ, E6) a b) w = w :=
      fun _ _ _ => rfl
    rw [← hcv]
    refine hf2.trans ?_
    show (mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E6) (fun y : E3 × C2 => chartF I.P Fm y.1 (I.P.gs • Xt y.2)) x₀ u) = _
    rw [hff u]
    have : (fun y : E3 × C2 => toE6 (chartF I.P Fm y.1 (I.P.gs • Xt y.2))) =
        Construction.PrequantumCert.npd6C I.P Fm ∘ ptMap I.P := rfl
    rw [this, fderiv_comp x₀ ((BulkTorsion.pcb_npd6C_diff I.P Fm) _) (ptMap_hasFDerivAt I.P x₀).differentiableAt]
    rfl
  have hKV : mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) I.D.proj p₀.1 v =
      fderiv ℝ (Construction.PrequantumCert.npd6C I.P Fm) (ptMap I.P x₀) (fderiv ℝ (ptMap I.P) x₀ u) :=
    (hKV1 p₀.1 hp).trans hKV2
  have hbp : bulkProj I.D p₀ = chartF I.P Fm x₀.1 (I.P.gs • Xt x₀.2) := by
    show ((I.D.proj p₀.1 : HcircOpens) : H) = _
    rw [hp]; exact I.N.lift_proj Fm x₀ hx
  have hθ : (Existence.atPoint (thetaCover I.D).val p₀) ![v] =
      I.P.gs * theta x₀.2 u.2 + I.N.A Fm (x₀.1, I.P.gs • Xt x₀.2) (u.1, I.P.gs • fderiv ℝ Xt x₀.2 u.2) := by
    rw [BulkTorsion.bt_theta_apply I.D p₀ v, hp]
    exact I.N.lift_theta Fm x₀ hx u
  have he : ∀ i : Fin 6, eC i p₀ ![v] = Curv.eLin I.P (chartF I.P Fm x₀.1 (I.P.gs • Xt x₀.2)) i
      (fderiv ℝ (Construction.PrequantumCert.npd6C I.P Fm) (ptMap I.P x₀) (fderiv ℝ (ptMap I.P) x₀ u)) := by
    intro i
    rw [BulkTorsion.bt_eC_apply I i p₀ v, hKV, hbp]
    rfl
  unfold coframeSq
  rw [hθ]
  simp only [he, fderiv_ptMap]
  rw [add_comm]
  rfl

end PcbPlus
end Approx
end EinsteinSmallDiameter
