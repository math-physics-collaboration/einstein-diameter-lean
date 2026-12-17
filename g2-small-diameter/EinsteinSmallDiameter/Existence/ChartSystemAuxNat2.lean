import EinsteinSmallDiameter.Existence.ChartSystemAuxNat
import EinsteinSmallDiameter.Existence.LocalScaledDefs
import EinsteinSmallDiameter.Existence.WeightedNorm

/-!
# Helpers of `ChartSystem.lean` (2): smoothness of natural operations, naturality of the chart reading

* `csn_isSmoothForm_dTheta`, `csn_isSmoothForm_opT`, `csn_isSmoothForm_star`: the forms
  `x ↦ DΘ_{φ x}(ζ x)`, `𝖳_{φ x}(ζ x)`, `∗_{φ x}(ζ x)` are `C¹` when `φ` is smooth positive and `ζ` is `C¹`.
* `csn_gaugeForm_apply`: `gaugeForm φ ζ x v = gaugeFun φ ζ x (v 0)`.
* `csn_scaled`, `csn_extDeriv_scaled`: the scaled chart reading `ρ(x)⁻ᵏ Φ_x^* u` at a point of the ball is
  `pullAlt` by the invertible map `B ∘ (ρ⁻¹ ·)`, and commutes with `d` up to the factor.
* `csn_gauge_algebra`: the scaling bookkeeping of `𝔤*`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Filter Set Metric

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem csn_contDiff_pullAlt_joint (k : ℕ) :
    ContDiff ℝ ∞ (fun p : (E7 →L[ℝ] E7) × Alt k => pullAlt p.1 p.2) := by
  let b := Module.finBasis ℝ (Alt k)
  have h : ∀ p : (E7 →L[ℝ] E7) × Alt k,
      pullAlt p.1 p.2 = ∑ i, (b.repr p.2 i) • pullAlt p.1 (b i) := by
    intro p
    let P : Alt k →L[ℝ] Alt k := ContinuousAlternatingMap.compContinuousLinearMapCLM p.1
    have hP : ∀ u, P u = pullAlt p.1 u := fun u => rfl
    calc pullAlt p.1 p.2 = P p.2 := (hP _).symm
      _ = P (∑ i, (b.repr p.2 i) • b i) := by rw [b.sum_repr]
      _ = ∑ i, (b.repr p.2 i) • P (b i) := by rw [map_sum]; simp only [map_smul]
      _ = _ := by simp only [hP]
  have : (fun p : (E7 →L[ℝ] E7) × Alt k => pullAlt p.1 p.2) =
      fun p => ∑ i, (b.repr p.2 i) • pullAlt p.1 (b i) := funext h
  rw [this]
  refine ContDiff.sum fun i _ => ?_
  have h1 : ContDiff ℝ ∞ (fun p : (E7 →L[ℝ] E7) × Alt k => b.repr p.2 i) :=
    (((LinearMap.toContinuousLinearMap (b.coord i)).contDiff (n := ∞)).comp
      (contDiff_snd (𝕜 := ℝ) (E := E7 →L[ℝ] E7) (F := Alt k)) :)
  exact h1.smul ((contDiff_pullAlt (b i)).comp contDiff_fst)


theorem csn_contDiffOn_tr {k l : ℕ} (Lc : Alt k →L[ℝ] Alt l)
    (hL : ∀ U : E7 ≃L[ℝ] E7, pullAlt (U : E7 →L[ℝ] E7) phi0 = phi0 → ∀ x,
      pullAlt (U : E7 →L[ℝ] E7) (Lc x) = Lc (pullAlt (U : E7 →L[ℝ] E7) x)) :
    ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt k => csnTr q.1 (fun x => Lc x) q.2)
      ({w : Alt 3 | IsPositive w} ×ˢ univ) := by
  refine contDiffOn_of_locally_contDiffOn (fun q hq => ?_)
  obtain ⟨U, hU, F, hF, hFw⟩ := exists_local_frame hq.1
  obtain ⟨V, hVU, hVo, hq1V⟩ := _root_.mem_nhds_iff.mp hU
  refine ⟨V ×ˢ univ, hVo.prod isOpen_univ, ⟨hq1V, trivial⟩, ?_⟩
  have hinv : ContDiffOn ℝ ∞ (fun w => ContinuousLinearMap.inverse (F w)) V := by
    intro w hw
    obtain ⟨A, hA, -⟩ := hFw w (hVU hw)
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (F w) := by
      rw [← hA]; exact contDiffAt_map_inverse A
    exact (h1.comp_contDiffWithinAt w ((hF.mono hVU) w hw))
  have hg : ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt k =>
      pullAlt (F q.1) (Lc (pullAlt (ContinuousLinearMap.inverse (F q.1)) q.2))) (V ×ˢ univ) := by
    have hF' : ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt k => F q.1) (V ×ˢ univ) :=
      (hF.mono hVU).comp contDiff_fst.contDiffOn (fun q hq => hq.1)
    have hI' : ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt k => ContinuousLinearMap.inverse (F q.1)) (V ×ˢ univ) :=
      hinv.comp contDiff_fst.contDiffOn (fun q hq => hq.1)
    have h2 : ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt k =>
        pullAlt (ContinuousLinearMap.inverse (F q.1)) q.2) (V ×ˢ univ) :=
      (csn_contDiff_pullAlt_joint k).comp_contDiffOn (hI'.prodMk contDiff_snd.contDiffOn)
    exact (csn_contDiff_pullAlt_joint l).comp_contDiffOn (hF'.prodMk (Lc.contDiff.comp_contDiffOn h2))
  refine (hg.mono inter_subset_right).congr (fun q hq' => ?_)
  obtain ⟨A, hA, hwA⟩ := hFw q.1 (hVU hq'.2.1)
  show csnTr q.1 (fun x => Lc x) q.2 = _
  have key := csn_tr_eq (fun x => Lc x) hL A q.2
  rw [← hwA] at key
  rw [key, ← hA]
  have : ContinuousLinearMap.inverse (A : E7 →L[ℝ] E7) = ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) :=
    ContinuousLinearMap.inverse_equiv A
  rw [this]


/-- `C¹` version of `isSmoothForm_comp_natural` (the first argument `∞`, the second `C¹`). -/
theorem csn_isSmoothForm_comp_natural {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] [T2Space M] {m : ℕ}
    (G : Alt 3 → Alt 3 → Alt m) (U : Set (Alt 3 × Alt 3)) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 3 => G p.1 p.2) U)
    (hUB : ∀ p ∈ U, ∀ B : E7 ≃L[ℝ] E7,
      (pullAlt (B : E7 →L[ℝ] E7) p.1, pullAlt (B : E7 →L[ℝ] E7) p.2) ∈ U)
    (hnat : ∀ p ∈ U, ∀ B : E7 ≃L[ℝ] E7,
      G (pullAlt (B : E7 →L[ℝ] E7) p.1) (pullAlt (B : E7 →L[ℝ] E7) p.2) =
        pullAlt (B : E7 →L[ℝ] E7) (G p.1 p.2))
    (φ η : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (hp : ∀ x, (atPoint (k := 3) φ x, atPoint (k := 3) η x) ∈ U) :
    TauCeti.IsSmoothForm 𝓘₇ 1 (ofPt fun x => G (atPoint (k := 3) φ x) (atPoint (k := 3) η x)) := by
  rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  set e := trivializationAt E7 (TangentSpace 𝓘₇) x with he
  have hbase : e.baseSet ∈ 𝓝 x :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)
  have hφ' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hφ) x
  have hη' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hη) x
  set rφ : M → Alt 3 := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (φ y) with hrφ
  set rη : M → Alt 3 := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (η y) with hrη
  have hrφs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3) 1 rφ x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact (hφ' w).of_le (by simp)
  have hrηs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3) 1 rη x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact hη' w
  have hpair : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3 × Alt 3) 1 (fun y => (rφ y, rη y)) x :=
    hrφs.prodMk_space hrηs
  let Bf : ∀ y, y ∈ e.baseSet → (E7 ≃L[ℝ] E7) := fun y hy => (e.continuousLinearEquivAt ℝ y hy).symm
  have hBf : ∀ y (hy : y ∈ e.baseSet), ((Bf y hy : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      e.symmL ℝ y := fun y hy => Trivialization.symm_continuousLinearEquivAt_eq' e hy
  have hmem : ∀ y (hy : y ∈ e.baseSet), (rφ y, rη y) ∈ U := fun y hy => by
    have := hUB _ (hp y) (Bf y hy)
    rw [hBf y hy] at this
    exact this
  have hGat : ContDiffAt ℝ 1 (fun p : Alt 3 × Alt 3 => G p.1 p.2) (rφ x, rη x) :=
    (hG.contDiffAt (hU.mem_nhds (hmem x (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)))).of_le (by simp)
  have hcomp := hGat.contMDiffAt.comp x hpair
  rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply] at hcomp
  refine (hcomp v).congr_of_eventuallyEq ?_
  filter_upwards [hbase] with y hy
  have := hnat _ (hp y) (Bf y hy)
  rw [hBf y hy] at this
  simp only [Function.comp]
  exact (congrArg (fun a : Alt m => a v) this).symm


/-- `𝖳` as a linear map. -/
noncomputable def csnOpTL : Alt 3 →ₗ[ℝ] Alt 3 where
  toFun := opT
  map_add' := fun a b => by
    unfold opT; rw [pi1_add]; module
  map_smul' := fun c a => by
    unfold opT; rw [pi1_smul]; simp only [RingHom.id_apply]; module

theorem csn_contDiffOn_opTφ :
    ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt 3 => opTφ q.1 q.2) ({w : Alt 3 | IsPositive w} ×ˢ univ) := by
  have h := csn_contDiffOn_tr (k := 3) (l := 3) (LinearMap.toContinuousLinearMap csnOpTL)
    (fun U hU x => csn_opT_stab U hU x)
  exact h

noncomputable def csnStarL : Alt 3 →L[ℝ] Alt 4 :=
  LinearMap.toContinuousLinearMap (o7.formHodgeStar three_add_four).toLinearMap

theorem csn_contDiffOn_starφ :
    ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt 3 => starφ q.1 three_add_four q.2)
      ({w : Alt 3 | IsPositive w} ×ˢ univ) :=
  csn_contDiffOn_tr (k := 3) (l := 4) csnStarL (fun U hU x => csn_star0_stab U hU three_add_four x)

theorem csn_contDiffOn_fderivTheta :
    ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 3 => (fderiv ℝ Theta p.1 p.2 : Alt 4))
      {p : Alt 3 × Alt 3 | IsPositive p.1} := by
  have hd := contDiffOn_Theta.fderiv_of_isOpen isOpen_setOf_isPositive (m := ∞) (by simp)
  exact (hd.comp (contDiff_fst.contDiffOn (s := {p : Alt 3 × Alt 3 | IsPositive p.1}))
    (fun ⦃p : Alt 3 × Alt 3⦄ (hp : IsPositive p.1) => hp)).clm_apply contDiff_snd.contDiffOn

section forms
variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M] [T2Space M]

theorem csn_isSmoothForm_dTheta (φ ζ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (hp : ∀ x, IsPositive (atPoint (k := 3) φ x)) :
    TauCeti.IsSmoothForm 𝓘₇ 1 (fun x => (fderiv ℝ Theta (φ x) (ζ x) : Alt 4)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 3 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  exact csn_isSmoothForm_comp_natural (fun w η => (fderiv ℝ Theta w η : Alt 4)) _ hUo
    csn_contDiffOn_fderivTheta (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => fderiv_Theta_pullAlt hp B p.2) φ ζ hφ hζ hp

theorem csn_isSmoothForm_opT (φ ζ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (hp : ∀ x, IsPositive (atPoint (k := 3) φ x)) :
    TauCeti.IsSmoothForm 𝓘₇ 1 (fun x => opTφ (φ x) (ζ x)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 3 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  exact csn_isSmoothForm_comp_natural (fun w η => opTφ w η) _ hUo
    (csn_contDiffOn_opTφ.mono (fun p hp => ⟨hp, trivial⟩)) (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => csn_opTφ_pullAlt hp B p.2) φ ζ hφ hζ hp

theorem csn_isSmoothForm_star (φ ζ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (hp : ∀ x, IsPositive (atPoint (k := 3) φ x)) :
    TauCeti.IsSmoothForm 𝓘₇ 1 (fun x => starφ (φ x) three_add_four (ζ x)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 3 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  exact csn_isSmoothForm_comp_natural (fun w η => starφ w three_add_four η) _ hUo
    (csn_contDiffOn_starφ.mono (fun p hp => ⟨hp, trivial⟩)) (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => csn_starφ_pullAlt hp B three_add_four p.2) φ ζ hφ hζ hp

end forms

theorem csn_pullAlt_smul' {k : ℕ} (a : ℝ) (B : E7 →L[ℝ] E7) (x : Alt k) :
    pullAlt B (a • x) = a • pullAlt B x := by ext v; rfl

theorem csn_pullAlt_neg {k : ℕ} (B : E7 →L[ℝ] E7) (x : Alt k) :
    pullAlt B (-x) = -pullAlt B x := by ext v; rfl

theorem csn_starφ_smul (w : Alt 3) {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (a : ℝ) (β : Alt k) :
    starφ w hkl (a • β) = a • starφ w hkl β := by
  unfold starφ
  rw [csn_pullAlt_smul', map_smul, csn_pullAlt_smul']

theorem csn_inner2φ_smul_right (w : Alt 3) (α β : Alt 2) (a : ℝ) :
    inner2φ w α (a • β) = a * inner2φ w α β := by
  unfold inner2φ
  rw [csn_pullAlt_smul', csn_altInner2_eq, csn_altInner2_eq, map_smul]; rfl

theorem csn_inner2φ_smul_left (w : Alt 3) (α β : Alt 2) (a : ℝ) :
    inner2φ w (a • α) β = a * inner2φ w α β := by
  unfold inner2φ
  rw [csn_pullAlt_smul', csn_altInner2_eq, csn_altInner2_eq]
  simp

theorem csn_inner2φ_add_left (w : Alt 3) (α α' β : Alt 2) :
    inner2φ w (α + α') β = inner2φ w α β + inner2φ w α' β := by
  unfold inner2φ
  rw [pullAlt_add, csn_altInner2_eq, csn_altInner2_eq, csn_altInner2_eq]
  simp

theorem csn_inner3φ_smul_right (w : Alt 3) (α β : Alt 3) (a : ℝ) :
    inner3φ w α (a • β) = a * inner3φ w α β := by
  unfold inner3φ
  rw [csn_pullAlt_smul', altInner3_eq_formInner, altInner3_eq_formInner, map_smul]; rfl

theorem csn_inner3φ_smul_left (w : Alt 3) (α β : Alt 3) (a : ℝ) :
    inner3φ w (a • α) β = a * inner3φ w α β := by
  unfold inner3φ
  rw [csn_pullAlt_smul', altInner3_eq_formInner, altInner3_eq_formInner]
  simp

theorem csn_inner3φ_add_left (w : Alt 3) (α α' β : Alt 3) :
    inner3φ w (α + α') β = inner3φ w α β + inner3φ w α' β := by
  unfold inner3φ
  rw [pullAlt_add, altInner3_eq_formInner, altInner3_eq_formInner, altInner3_eq_formInner]
  simp

theorem csn_curryLeft_pullAlt {n : ℕ} (S : E7 →L[ℝ] E7) (Om : Alt (n + 1)) (Z : E7) :
    (pullAlt S Om).curryLeft Z = pullAlt S (Om.curryLeft (S Z)) := by
  ext v
  simp only [pullAlt_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

section gauge
variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]

theorem csn_gaugeFun_add (φ ζ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (x : M) (Z Z' : E7) :
    gaugeFun φ ζ x (Z + Z') = gaugeFun φ ζ x Z + gaugeFun φ ζ x Z' := by
  have key : ∀ (w : Alt 3) (Ω : Alt 4) (κ : Alt 2) (η : Alt 3),
      inner2φ w (w.curryLeft (Z + Z')) κ + inner3φ w (Ω.curryLeft (Z + Z')) η =
        (inner2φ w (w.curryLeft Z) κ + inner3φ w (Ω.curryLeft Z) η) +
          (inner2φ w (w.curryLeft Z') κ + inner3φ w (Ω.curryLeft Z') η) := by
    intro w Ω κ η
    rw [map_add, map_add, csn_inner2φ_add_left, csn_inner3φ_add_left]
    ring
  exact key (φ x) (atPoint (k := 4) (TauCeti.mextDeriv φ) x) (codiff3 φ ζ x) (ζ x)

theorem csn_gaugeFun_smul (φ ζ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (x : M) (a : ℝ) (Z : E7) :
    gaugeFun φ ζ x (a • Z) = a * gaugeFun φ ζ x Z := by
  have key : ∀ (w : Alt 3) (Ω : Alt 4) (κ : Alt 2) (η : Alt 3),
      inner2φ w (w.curryLeft (a • Z)) κ + inner3φ w (Ω.curryLeft (a • Z)) η =
        a * (inner2φ w (w.curryLeft Z) κ + inner3φ w (Ω.curryLeft Z) η) := by
    intro w Ω κ η
    rw [map_smul, map_smul, csn_inner2φ_smul_left, csn_inner3φ_smul_left]
    ring
  exact key (φ x) (atPoint (k := 4) (TauCeti.mextDeriv φ) x) (codiff3 φ ζ x) (ζ x)

theorem csn_gaugeForm_apply (φ ζ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (x : M) (v : Fin 1 → E7) :
    (gaugeForm φ ζ x : Alt 1) v = gaugeFun φ ζ x (v 0) := by
  let ℓ : E7 →ₗ[ℝ] ℝ :=
    { toFun := gaugeFun φ ζ x
      map_add' := csn_gaugeFun_add φ ζ x
      map_smul' := fun a Z => by simpa using csn_gaugeFun_smul φ ζ x a Z }
  have h1 : gaugeFun φ ζ x (v 0) = ∑ i, E7.coord i (v 0) * gaugeFun φ ζ x (E7.e i) := by
    have := congrArg ℓ (E7.eq_sum_e (v 0))
    simp only [map_sum, map_smul, smul_eq_mul] at this
    exact this
  rw [h1]
  have h3 : ((∑ i, gaugeFun φ ζ x (E7.e i) •
      ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord i) : Alt 1)) v =
        ∑ i, E7.coord i (v 0) * gaugeFun φ ζ x (E7.e i) := by
    rw [ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord i)) v = E7.coord i (v 0) := rfl
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [h4]; ring
  exact h3

end gauge

theorem csn_rho_pos (D : G2Datum) (x : D.M) : 0 < D.ρ x := by
  unfold G2Datum.ρ
  refine lt_min (lt_max_of_lt_right D.gs_pos) (by linarith [D.gs_pos, D.gs_lt, D.LT_lt])

section natural
variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0}

theorem csn_ρ_inv_ne (x : D.M) : (D.ρ x)⁻¹ ≠ 0 := inv_ne_zero (csn_rho_pos D x).ne'

theorem csn_exists_B (A : ScaleAtlas D c₀ C₀ α) (x : D.M) {p : E7} (hp : p ∈ ball (0 : E7) c₀) :
    ∃ B : E7 ≃L[ℝ] E7, (B : E7 →L[ℝ] E7) = mfderiv 𝓘₇ 𝓘₇ (A.chart x) p := by
  obtain ⟨B0, hB⟩ := A.isInvertible x p hp
  exact ⟨B0, hB⟩

theorem csn_reading (A : ScaleAtlas D c₀ C₀ α) (x : D.M) {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    {p : E7} (B : E7 ≃L[ℝ] E7) (hB : (B : E7 →L[ℝ] E7) = mfderiv 𝓘₇ 𝓘₇ (A.chart x) p) :
    chartReading (A.chart x) u p = pullAlt (B : E7 →L[ℝ] E7) (atPoint u (A.chart x p)) := by
  unfold chartReading pullAlt
  rw [hB]; rfl

theorem csn_scaled (A : ScaleAtlas D c₀ C₀ α) (x : D.M) {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    {p : E7} (B : E7 ≃L[ℝ] E7) (hB : (B : E7 →L[ℝ] E7) = mfderiv 𝓘₇ 𝓘₇ (A.chart x) p)
    (c : ℝ) (hc : c ≠ 0) :
    c ^ k • chartReading (A.chart x) u p =
      pullAlt ((csnSc B hc : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (atPoint u (A.chart x p)) := by
  rw [csn_pullAlt_Sc, csn_reading A x u B hB]

theorem csn_extDeriv_scaled (A : ScaleAtlas D c₀ C₀ α) (x : D.M) {k : ℕ}
    (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hu : TauCeti.IsSmoothForm 𝓘₇ 1 u) (c : ℝ) (p : E7) :
    atPoint (k := k + 1) (TauCeti.mextDeriv (M := E7) (fun y => c • chartReading (A.chart x) u y)) p =
      c • chartReading (A.chart x) (TauCeti.mextDeriv u) p := by
  have h1 : atPoint (k := k + 1) (TauCeti.mextDeriv (M := E7) (fun y => c • chartReading (A.chart x) u y)) p =
      extDeriv (fun y => c • chartReading (A.chart x) u y) p := TauCeti.mextDeriv_eq_extDeriv _ p
  rw [h1]
  have h2 : (fun y => c • chartReading (A.chart x) u y) = c • chartReading (A.chart x) u := rfl
  rw [h2, extDeriv_smul, chartReading_mextDeriv (A.chart x) ((A.smooth x).of_le (by simp)) u hu p]

theorem csn_mextDeriv_congr {k : ℕ} {f g : E7 → Alt k} {p : E7} (h : f =ᶠ[𝓝 p] g) :
    atPoint (k := k + 1) (TauCeti.mextDeriv (M := E7) (f : TauCeti.RoughForm 𝓘₇ E7 ℝ k)) p =
      atPoint (k := k + 1) (TauCeti.mextDeriv (M := E7) (g : TauCeti.RoughForm 𝓘₇ E7 ℝ k)) p := by
  have h1 : atPoint (k := k + 1) (TauCeti.mextDeriv (M := E7) (f : TauCeti.RoughForm 𝓘₇ E7 ℝ k)) p =
      extDeriv f p := TauCeti.mextDeriv_eq_extDeriv _ p
  have h2 : atPoint (k := k + 1) (TauCeti.mextDeriv (M := E7) (g : TauCeti.RoughForm 𝓘₇ E7 ℝ k)) p =
      extDeriv g p := TauCeti.mextDeriv_eq_extDeriv _ p
  rw [h1, h2]
  exact h.extDeriv_eq

/-- `x ↦ DΘ_{φ x}(ζ x)` as a form. -/
noncomputable def csnU1 (D : G2Datum) (ζ : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) : TauCeti.RoughForm 𝓘₇ D.M ℝ 4 :=
  fun y => (fderiv ℝ Theta (atPoint (k := 3) D.φ y) (atPoint (k := 3) ζ y) : Alt 4)

/-- `x ↦ 𝖳_{φ x}(ζ x)` as a form. -/
noncomputable def csnT (D : G2Datum) (ζ : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) : TauCeti.RoughForm 𝓘₇ D.M ℝ 3 :=
  fun y => opTφ (atPoint (k := 3) D.φ y) (atPoint (k := 3) ζ y)

/-- `x ↦ ∗_{φ x}(𝖳_{φ x} ζ x)` as a form. -/
noncomputable def csnS (D : G2Datum) (ζ : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) : TauCeti.RoughForm 𝓘₇ D.M ℝ 4 :=
  fun y => starφ (atPoint (k := 3) D.φ y) three_add_four (atPoint (k := 3) (csnT D ζ) y)

end natural

theorem csn_curryLeft_smul {n : ℕ} (c : ℝ) (Om : Alt (n + 1)) (Z : E7) :
    (c • Om).curryLeft Z = c • Om.curryLeft Z := by
  ext v; rfl

theorem csn_gauge_algebra (wp : Alt 3) (hwp : IsPositive wp) (S B : E7 ≃L[ℝ] E7) {c : ℝ} (hc : c ≠ 0)
    (Z : E7) (hSZ : S Z = c • B Z) (κ : Alt 2) (Ω : Alt 4) (η : Alt 3) :
    inner2φ (pullAlt (S : E7 →L[ℝ] E7) wp) ((pullAlt (S : E7 →L[ℝ] E7) wp).curryLeft Z)
        (c⁻¹ • pullAlt (S : E7 →L[ℝ] E7) κ) +
      inner3φ (pullAlt (S : E7 →L[ℝ] E7) wp) ((c⁻¹ • pullAlt (S : E7 →L[ℝ] E7) Ω).curryLeft Z)
        (pullAlt (S : E7 →L[ℝ] E7) η) =
    inner2φ wp (wp.curryLeft (B Z)) κ + inner3φ wp (Ω.curryLeft (B Z)) η := by
  have e1 : (pullAlt (S : E7 →L[ℝ] E7) wp).curryLeft Z = c • pullAlt (S : E7 →L[ℝ] E7) (wp.curryLeft (B Z)) := by
    rw [csn_curryLeft_pullAlt]
    show pullAlt (S : E7 →L[ℝ] E7) (wp.curryLeft (S Z)) = _
    rw [hSZ, map_smul, csn_pullAlt_smul']
  have e2 : (c⁻¹ • pullAlt (S : E7 →L[ℝ] E7) Ω).curryLeft Z =
      pullAlt (S : E7 →L[ℝ] E7) (Ω.curryLeft (B Z)) := by
    rw [csn_curryLeft_smul, csn_curryLeft_pullAlt]
    show c⁻¹ • pullAlt (S : E7 →L[ℝ] E7) (Ω.curryLeft (S Z)) = _
    rw [hSZ, map_smul, csn_pullAlt_smul', smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [e1, e2, csn_inner2φ_smul_left, csn_inner2φ_smul_right,
    csn_inner2φ_pullAlt hwp S, csn_inner3φ_pullAlt hwp S]
  field_simp

/-- The three components of `𝒟_{𝖳,ω}` on a form `ζ` over a manifold `M` with background `ω`:
`(dζ, d(DΘ_ω ζ), 𝔤*_ω(𝖳_ω ζ))`, at the point `x`. -/
noncomputable def dTComponents {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    (bg ζ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (x : M) : Alt 4 × Alt 5 × Alt 1 :=
  (atPoint (k := 4) (TauCeti.mextDeriv ζ) x,
    atPoint (k := 5) (TauCeti.mextDeriv (fun y => (fderiv ℝ Theta (bg y) (ζ y) : Alt 4))) x,
    atPoint (k := 1) (gaugeForm bg (fun y => opTφ (bg y) (ζ y))) x)

theorem csn_dT_natural (D : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (ζ : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (x : D.M) :
    ∀ p ∈ ball (0 : E7) c₀,
      ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) (D.P ζ) p,
        (D.ρ x)⁻¹ ^ 4 • chartReading (A.chart x) (D.dThetaPrime ζ) p,
        chartReading (A.chart x) (D.gaugeT ζ) p) =
      dTComponents (M := E7) (fun q => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ q)
        (fun q => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) ζ q) p -
        ((D.τ₀ * D.ρ x) • (fderiv ℝ Theta ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ p)
          ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) ζ p) : Alt 4), 0, 0) := by
  intro p hp
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (D.ρ x)⁻¹ := ⟨_, rfl⟩
  rw [← hcdef]
  have hc : c ≠ 0 := by rw [hcdef]; exact csn_ρ_inv_ne x
  have hρc : D.ρ x * c ^ 4 = c ^ 3 := by
    have := (csn_rho_pos D x).ne'
    rw [hcdef]; field_simp
  have hφ1 : TauCeti.IsSmoothForm 𝓘₇ 1 D.φ := D.smooth.of_le (by simp)
  have hu1 : TauCeti.IsSmoothForm 𝓘₇ 1 (csnU1 D ζ) :=
    csn_isSmoothForm_dTheta D.φ ζ D.smooth hζ D.positive
  have hη : TauCeti.IsSmoothForm 𝓘₇ 1 (csnT D ζ) :=
    csn_isSmoothForm_opT D.φ ζ D.smooth hζ D.positive
  have hF : TauCeti.IsSmoothForm 𝓘₇ 1 (csnS D ζ) :=
    csn_isSmoothForm_star D.φ _ D.smooth hη D.positive
  -- pointwise naturality at points of the ball
  have hnatΘ : ∀ y ∈ ball (0 : E7) c₀,
      (fderiv ℝ Theta (c ^ 3 • chartReading (A.chart x) D.φ y) (c ^ 3 • chartReading (A.chart x) ζ y) : Alt 4) =
        c ^ 4 • chartReading (A.chart x) (csnU1 D ζ) y := by
    intro y hy
    obtain ⟨B, hB⟩ := csn_exists_B A x hy
    rw [csn_scaled A x D.φ B hB c hc, csn_scaled A x ζ B hB c hc, csn_scaled A x (csnU1 D ζ) B hB c hc,
      fderiv_Theta_pullAlt (show IsPositive (atPoint (k := 3) D.φ (A.chart x y)) from D.positive _)]
    rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · -- first component
    obtain ⟨B, hB⟩ := csn_exists_B A x hp
    show c ^ 3 • chartReading (A.chart x) (D.P ζ) p =
      atPoint (k := 4) (TauCeti.mextDeriv (M := E7) (fun y => c ^ 3 • chartReading (A.chart x) ζ y)) p -
        (D.τ₀ * D.ρ x) • (fderiv ℝ Theta (c ^ 3 • chartReading (A.chart x) D.φ p)
          (c ^ 3 • chartReading (A.chart x) ζ p) : Alt 4)
    rw [csn_extDeriv_scaled A x ζ hζ, hnatΘ p hp]
    have : chartReading (A.chart x) (D.P ζ) p =
        chartReading (A.chart x) (TauCeti.mextDeriv ζ) p -
          D.τ₀ • chartReading (A.chart x) (csnU1 D ζ) p := by
      rw [csn_reading A x (D.P ζ) B hB, csn_reading A x (TauCeti.mextDeriv ζ) B hB,
        csn_reading A x (csnU1 D ζ) B hB, ← csn_pullAlt_smul', ← pullAlt_sub]
      rfl
    have hk : (D.τ₀ * D.ρ x) * c ^ 4 = c ^ 3 * D.τ₀ := by rw [mul_assoc, hρc]; ring
    rw [this, smul_sub, smul_smul, smul_smul, hk]
  · -- second component
    show c ^ 4 • chartReading (A.chart x) (D.dThetaPrime ζ) p =
      (dTComponents (M := E7) (fun q => c ^ 3 • chartReading (A.chart x) D.φ q)
        (fun q => c ^ 3 • chartReading (A.chart x) ζ q) p).2.1 - 0
    rw [sub_zero]
    show c ^ 4 • chartReading (A.chart x) (D.dThetaPrime ζ) p =
      atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y =>
        (fderiv ℝ Theta (c ^ 3 • chartReading (A.chart x) D.φ y)
          (c ^ 3 • chartReading (A.chart x) ζ y) : Alt 4))) p
    have e1 : atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y =>
        (fderiv ℝ Theta (c ^ 3 • chartReading (A.chart x) D.φ y)
          (c ^ 3 • chartReading (A.chart x) ζ y) : Alt 4))) p =
        atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y => c ^ 4 • chartReading (A.chart x)
          (csnU1 D ζ) y)) p :=
      csn_mextDeriv_congr (by
        filter_upwards [isOpen_ball.mem_nhds hp] with y hy
        exact hnatΘ y hy)
    rw [e1, csn_extDeriv_scaled A x _ hu1]
    rfl
  · -- third component (gauge)
    obtain ⟨B, hB⟩ := csn_exists_B A x hp
    have hwp : IsPositive (atPoint (k := 3) D.φ (A.chart x p)) := D.positive _
    -- the scaled form `𝖳ζ` and the star of it, on the ball
    have hTt : ∀ y ∈ ball (0 : E7) c₀,
        opTφ (c ^ 3 • chartReading (A.chart x) D.φ y) (c ^ 3 • chartReading (A.chart x) ζ y) =
          c ^ 3 • chartReading (A.chart x) (csnT D ζ) y := by
      intro y hy
      obtain ⟨B', hB'⟩ := csn_exists_B A x hy
      rw [csn_scaled A x D.φ B' hB' c hc, csn_scaled A x ζ B' hB' c hc,
        csn_scaled A x (csnT D ζ) B' hB' c hc,
        csn_opTφ_pullAlt (show IsPositive (atPoint (k := 3) D.φ (A.chart x y)) from D.positive _)]
      rfl
    have hstar : ∀ y ∈ ball (0 : E7) c₀,
        starφ (c ^ 3 • chartReading (A.chart x) D.φ y) three_add_four
          (opTφ (c ^ 3 • chartReading (A.chart x) D.φ y) (c ^ 3 • chartReading (A.chart x) ζ y)) =
          c ^ 4 • chartReading (A.chart x) (csnS D ζ) y := by
      intro y hy
      obtain ⟨B', hB'⟩ := csn_exists_B A x hy
      rw [hTt y hy, csn_scaled A x D.φ B' hB' c hc, csn_scaled A x (csnT D ζ) B' hB' c hc,
        csn_scaled A x (csnS D ζ) B' hB' c hc,
        csn_starφ_pullAlt (show IsPositive (atPoint (k := 3) D.φ (A.chart x y)) from D.positive _)]
      rfl
    have hd5 : atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y =>
        starφ (c ^ 3 • chartReading (A.chart x) D.φ y) three_add_four
          (opTφ (c ^ 3 • chartReading (A.chart x) D.φ y) (c ^ 3 • chartReading (A.chart x) ζ y)))) p =
        c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 5) (TauCeti.mextDeriv (csnS D ζ)) (A.chart x p)) := by
      have e1 : atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y =>
          starφ (c ^ 3 • chartReading (A.chart x) D.φ y) three_add_four
            (opTφ (c ^ 3 • chartReading (A.chart x) D.φ y) (c ^ 3 • chartReading (A.chart x) ζ y)))) p =
          atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y => c ^ 4 • chartReading (A.chart x)
            (csnS D ζ) y)) p :=
        csn_mextDeriv_congr (by
          filter_upwards [isOpen_ball.mem_nhds hp] with y hy
          exact hstar y hy)
      rw [e1, csn_extDeriv_scaled A x _ hF, csn_reading A x _ B hB, csn_pullAlt_Sc, smul_smul]
      congr 1; field_simp
    have hdφ : atPoint (k := 4) (TauCeti.mextDeriv (M := E7) (fun y => c ^ 3 • chartReading (A.chart x) D.φ y)) p =
        c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) (A.chart x p)) := by
      rw [csn_extDeriv_scaled A x D.φ hφ1, csn_reading A x _ B hB, csn_pullAlt_Sc, smul_smul]
      congr 1; field_simp
    have hφp : c ^ 3 • chartReading (A.chart x) D.φ p =
        pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) D.φ (A.chart x p)) :=
      csn_scaled A x D.φ B hB c hc
    have hηp : opTφ (c ^ 3 • chartReading (A.chart x) D.φ p) (c ^ 3 • chartReading (A.chart x) ζ p) =
        pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) (csnT D ζ) (A.chart x p)) := by
      rw [csn_scaled A x D.φ B hB c hc, csn_scaled A x ζ B hB c hc, csn_opTφ_pullAlt hwp]
      rfl
    have hcodiff : codiff3 (M := E7) (fun q => c ^ 3 • chartReading (A.chart x) D.φ q)
        (fun y => opTφ (c ^ 3 • chartReading (A.chart x) D.φ y) (c ^ 3 • chartReading (A.chart x) ζ y)) p =
        c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7) (codiff3 D.φ (csnT D ζ) (A.chart x p)) := by
      show -(starφ (c ^ 3 • chartReading (A.chart x) D.φ p) five_add_two
        (atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y =>
          starφ (c ^ 3 • chartReading (A.chart x) D.φ y) three_add_four
            (opTφ (c ^ 3 • chartReading (A.chart x) D.φ y) (c ^ 3 • chartReading (A.chart x) ζ y)))) p)) =
        c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7) (-(starφ (atPoint (k := 3) D.φ (A.chart x p)) five_add_two
          (atPoint (k := 5) (TauCeti.mextDeriv (csnS D ζ)) (A.chart x p))))
      rw [hd5, hφp, csn_starφ_smul, csn_starφ_pullAlt hwp, csn_pullAlt_neg, smul_neg]
    have key : ∀ Z : E7, gaugeFun (M := E7) (fun q => c ^ 3 • chartReading (A.chart x) D.φ q)
        (fun y => opTφ (c ^ 3 • chartReading (A.chart x) D.φ y) (c ^ 3 • chartReading (A.chart x) ζ y)) p Z =
        gaugeFun D.φ (csnT D ζ) (A.chart x p) (B Z) := by
      intro Z
      have hSZ : csnSc B hc Z = c • B Z := by
        simp [csnSc]
      have halg := csn_gauge_algebra (atPoint (k := 3) D.φ (A.chart x p)) hwp (csnSc B hc) B hc Z hSZ
        (codiff3 D.φ (csnT D ζ) (A.chart x p))
        (atPoint (k := 4) (TauCeti.mextDeriv D.φ) (A.chart x p))
        (atPoint (k := 3) (csnT D ζ) (A.chart x p))
      have eL : gaugeFun (M := E7) (fun q => c ^ 3 • chartReading (A.chart x) D.φ q)
          (fun y => opTφ (c ^ 3 • chartReading (A.chart x) D.φ y) (c ^ 3 • chartReading (A.chart x) ζ y)) p Z =
          inner2φ (pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) D.φ (A.chart x p)))
            ((pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) D.φ (A.chart x p))).curryLeft Z)
            (c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7) (codiff3 D.φ (csnT D ζ) (A.chart x p))) +
          inner3φ (pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) D.φ (A.chart x p)))
            ((c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7)
              (atPoint (k := 4) (TauCeti.mextDeriv D.φ) (A.chart x p))).curryLeft Z)
            (pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) (csnT D ζ) (A.chart x p))) := by
        show inner2φ (c ^ 3 • chartReading (A.chart x) D.φ p)
            ((c ^ 3 • chartReading (A.chart x) D.φ p).curryLeft Z)
            (codiff3 (M := E7) (fun q => c ^ 3 • chartReading (A.chart x) D.φ q)
              (fun y => opTφ (c ^ 3 • chartReading (A.chart x) D.φ y) (c ^ 3 • chartReading (A.chart x) ζ y)) p) +
          inner3φ (c ^ 3 • chartReading (A.chart x) D.φ p)
            ((atPoint (k := 4) (TauCeti.mextDeriv (M := E7) (fun y => c ^ 3 • chartReading (A.chart x) D.φ y)) p).curryLeft Z)
            (opTφ (c ^ 3 • chartReading (A.chart x) D.φ p) (c ^ 3 • chartReading (A.chart x) ζ p)) = _
        rw [hcodiff, hdφ, hηp, hφp]
      rw [eL]
      exact halg
    show chartReading (A.chart x) (D.gaugeT ζ) p = (dTComponents (M := E7) (fun q => c ^ 3 • chartReading (A.chart x) D.φ q)
        (fun q => c ^ 3 • chartReading (A.chart x) ζ q) p).2.2 - 0
    rw [sub_zero]
    ext v
    rw [csn_reading A x _ B hB]
    show (pullAlt (B : E7 →L[ℝ] E7) (gaugeForm D.φ (csnT D ζ) (A.chart x p))) v =
      (gaugeForm (M := E7) (fun q => c ^ 3 • chartReading (A.chart x) D.φ q)
        (fun y => opTφ (c ^ 3 • chartReading (A.chart x) D.φ y) (c ^ 3 • chartReading (A.chart x) ζ y)) p) v
    have h1 := csn_gaugeForm_apply D.φ (csnT D ζ) (A.chart x p) (fun i => B (v i))
    have h2 := csn_gaugeForm_apply (M := E7) (fun q => c ^ 3 • chartReading (A.chart x) D.φ q)
        (fun y => opTφ (c ^ 3 • chartReading (A.chart x) D.φ y) (c ^ 3 • chartReading (A.chart x) ζ y)) p v
    exact h1.trans ((key (v 0)).symm.trans h2.symm)

namespace ScaleAtlas

variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)

/-- Point-`p` reverse comparison: `‖ρ(x)^{-k} Φ_x^*u (p)‖ ≤ C₀^{k/2} |u(Φ_x p)|_{g_φ}`. -/
theorem csn_norm_reading_le_formNorm (hc₀ : 0 < c₀) {k : ℕ}
    (u : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ k) (x : D.M) (p : E7) (hp : p ∈ ball (0 : E7) c₀) :
    ‖(D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p‖ ≤
      C₀ ^ ((k : ℝ) / 2) * formNorm (D.φ (A.chart x p)) (atPoint u (A.chart x p)) := by
  set Φ := A.chart x with hΦ
  obtain ⟨B0', hB0⟩ := A.isInvertible x p hp
  let B0 : E7 ≃L[ℝ] E7 := B0'
  have hB0' : ∀ v : E7, B0 v = mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p v := fun v => by
    show B0' v = _
    rw [← hB0]; rfl
  set r := (D.ρ x)⁻¹ with hr
  have hrpos : 0 < r := inv_pos.2 (D.ρ_pos x)
  obtain ⟨A', hA'⟩ := D.positive (Φ p)
  rw [stdPhi_eq_phi0] at hA'
  have hA'' : D.φ (Φ p) = pullAlt (A' : E7 →L[ℝ] E7) stdPhi := by rw [stdPhi_eq_phi0]; exact hA'
  have hcomp : ∀ {j : ℕ} (w : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ j),
      chartReading Φ w p = (w (Φ p)).compContinuousLinearMap ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
    intro j w
    unfold chartReading
    have : (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p : E7 →L[ℝ] E7) = ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
      ext v; exact (hB0' v).symm
    rw [this]
  let E : E7 ≃L[ℝ] E7 := ContinuousLinearEquiv.equivOfInverse
    (r • ((A' : E7 →L[ℝ] E7).comp ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)))
    (((B0.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp
      (r⁻¹ • ContinuousLinearMap.id ℝ E7)))
    (fun v => by simp [smul_smul, hrpos.ne'])
    (fun v => by simp [smul_smul, hrpos.ne'])
  have hE : ∀ v, E v = r • A' (B0 v) := fun v => by simp [E]
  have hframe : r ^ 3 • chartReading Φ D.φ p = pullAlt (E : E7 →L[ℝ] E7) stdPhi := by
    rw [hcomp, hA'']
    ext v
    change r ^ 3 * stdPhi (fun i => A' (B0 (v i))) = stdPhi (fun i => E (v i))
    have h1 : (fun i => E (v i)) = fun i => r • A' (B0 (v i)) := funext fun i => hE _
    rw [h1]
    have e2 := stdPhi.toContinuousMultilinearMap.map_smul_univ (fun _ => r)
      (fun i => A' (B0 (v i)))
    have e3 : stdPhi (fun i => r • A' (B0 (v i))) = (∏ _i : Fin 3, r) * stdPhi (fun i => A' (B0 (v i))) := e2
    rw [e3]
    simp
  have hmet := A.metric_equiv x p hp
  simp only [hΦ] at hframe
  rw [show (D.ρ x)⁻¹ = r from rfl, hframe] at hmet
  have hmet' : ∀ v, C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖E v‖ ^ 2 ∧ ‖E v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2 := by
    intro v; have := hmet v; rwa [norm_frame_apply_eq] at this
  have hC : 0 < C₀ := A.C₀_pos hc₀ x
  have hEv : ∀ w, ‖E w‖ ≤ Real.sqrt C₀ * ‖w‖ := by
    intro w
    have h3 := (hmet' w).2
    calc ‖E w‖ = Real.sqrt (‖E w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (C₀ * ‖w‖ ^ 2) := Real.sqrt_le_sqrt h3
      _ = _ := by rw [Real.sqrt_mul hC.le, Real.sqrt_sq (norm_nonneg _)]
  have hnorm : ‖(E : E7 →L[ℝ] E7)‖ ≤ Real.sqrt C₀ :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hEv
  have hfn : formNorm (D.φ (Φ p)) (atPoint u (Φ p)) =
      ‖pullAlt ((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (u (Φ p))‖ := by
    rw [hA'', formNorm_eq]; rfl
  have hid : r ^ k • (u (Φ p)).compContinuousLinearMap ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      (pullAlt ((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (u (Φ p))).compContinuousLinearMap
        (E : E7 →L[ℝ] E7) := by
    ext v
    have h1 : (fun i => A'.symm ((E : E7 →L[ℝ] E7) (v i))) = fun i => r • B0 (v i) := by
      ext i; simp [hE]
    have e2 := (u (Φ p)).toContinuousMultilinearMap.map_smul_univ (fun _ => r) (fun i => B0 (v i))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e2
    simp only [ContinuousAlternatingMap.smul_apply]
    erw [ContinuousAlternatingMap.compContinuousLinearMap_apply, pullAlt_apply]
    exact ((congrArg (u (Φ p)) h1).trans e2).symm
  rw [hfn, hcomp u, hid]
  refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Fintype.card_fin]
  have hk : C₀ ^ ((k : ℝ) / 2) = Real.sqrt C₀ ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hC.le]; congr 1; ring
  rw [hk, mul_comm]
  gcongr

end ScaleAtlas

theorem csn_gaugeT_zero (D : G2Datum) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (h : GaugeCondT D.φ η) :
    D.gaugeT η = 0 := by
  funext y
  show (∑ i, gaugeFun D.φ (fun z => opTφ (D.φ z) (η z)) y (E7.e i) •
    ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord i) : Alt 1) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h y (E7.e i), zero_smul]

theorem csn_nonlinear_natural (D : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0}
    (A : ScaleAtlas D c₀ C₀ α) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (hpos : ∀ x, IsPositive (D.φ x + η x))
    (heq : ∀ x, atPoint (k := 4)
      (TauCeti.mextDeriv (fun y => D.φ y + η y)) x = D.τ₀ • Theta (D.φ x + η x))
    (hgauge : GaugeCondT D.φ η) (x : D.M) :
    ∀ p ∈ ball (0 : E7) c₀,
      atPoint (k := 4) (TauCeti.mextDeriv (M := E7)
        (fun y => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ y +
          (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η y)) p =
        (D.τ₀ * D.ρ x) • Theta ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ p +
          (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η p) ∧
      (dTComponents (M := E7) (fun q => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ q)
        (fun q => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η q) p).2.2 = 0 ∧
      ‖(D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η p‖ ≤
        C₀ ^ ((3 : ℝ) / 2) * formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p)) := by
  intro p hp
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (D.ρ x)⁻¹ := ⟨_, rfl⟩
    rw [← hcdef]
    have hc : c ≠ 0 := by rw [hcdef]; exact csn_ρ_inv_ne x
    have hρc : D.ρ x * c ^ 4 = c ^ 3 := by
      have := (csn_rho_pos D x).ne'
      rw [hcdef]; field_simp
    obtain ⟨B, hB⟩ := csn_exists_B A x hp
    have hφ1 : TauCeti.IsSmoothForm 𝓘₇ 1 D.φ := D.smooth.of_le (by simp)
    have hφη : TauCeti.IsSmoothForm 𝓘₇ 1 (fun y => D.φ y + η y) := hφ1.add hη
    have hfun : (fun y => c ^ 3 • chartReading (A.chart x) D.φ y + c ^ 3 • chartReading (A.chart x) η y) =
        fun y => c ^ 3 • chartReading (A.chart x) (fun z => D.φ z + η z) y := by
      funext y
      rw [← smul_add]
      congr 1
    rw [hfun, csn_extDeriv_scaled A x _ hφη, csn_reading A x _ B hB]
    have hsum : c ^ 3 • chartReading (A.chart x) D.φ p + c ^ 3 • chartReading (A.chart x) η p =
        pullAlt (csnSc B hc : E7 →L[ℝ] E7) (D.φ (A.chart x p) + η (A.chart x p)) := by
      rw [csn_scaled A x D.φ B hB c hc, csn_scaled A x η B hB c hc, ← pullAlt_add]
      rfl
    rw [hsum, Theta_pullAlt (hpos (A.chart x p)), csn_pullAlt_Sc, heq (A.chart x p), csn_pullAlt_smul',
      smul_smul, smul_smul]
    congr 1
    have : D.τ₀ * D.ρ x * c ^ 4 = c ^ 3 * D.τ₀ := by rw [mul_assoc, hρc]; ring
    rw [this]
  · have h := csn_dT_natural D A η hη x p hp
    have h3 := congrArg (fun t => t.2.2) h
    simp only at h3
    rw [csn_gaugeT_zero D η hgauge] at h3
    have h0 : chartReading (A.chart x) (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ 1) p = 0 := by
      ext v; rfl
    rw [h0] at h3
    simpa using h3.symm
  · have hc₀ : 0 < c₀ := by
      have := mem_ball.1 hp
      exact lt_of_le_of_lt dist_nonneg this
    exact ScaleAtlas.csn_norm_reading_le_formNorm A hc₀ η x p hp

end Existence
end EinsteinSmallDiameter
