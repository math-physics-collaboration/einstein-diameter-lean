import EinsteinSmallDiameter.Approx.VolumeBulkAux2
import EinsteinSmallDiameter.Approx.DiamBulkAux2
import EinsteinSmallDiameter.Approx.Maps
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import EinsteinSmallDiameter.Existence.E7Measure

/-!
# Helpers for `VolumeBulk`: the parametrisation `bulk_param_cover`

* `vbx_sec`: local smooth sections of `bulkProj`, in the coordinates `toE6`, valued in `BulkCover`;
-/

open MeasureTheory Set Filter
open scoped ENNReal Manifold Topology ContDiff

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem vbx_nonempty (I : ConstructionInput) : Nonempty (BulkCover I.D) := by
  haveI : ConnectedSpace (Bulk I.D) := bulk_connected I.D
  obtain ⟨x⟩ := (inferInstance : Nonempty (Bulk I.D))
  induction x using Quotient.inductionOn with
  | h p => exact ⟨p⟩

/-- Local smooth sections of `bulkProj` over coordinates `z ∈ E6` with `R < rmin`, valued in `BulkCover`. -/
theorem vbx_sec (I : ConstructionInput) (p0 : BulkCover I.D) (z : E6)
    (hz : I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z)) :
    ∃ W : Set E6, IsOpen W ∧ z ∈ W ∧ ∃ σ : E6 → BulkCover I.D,
      ContMDiffOn 𝓘(ℝ, E6) 𝓘₇ ∞ σ W ∧ ∀ w ∈ W, toE6 (bulkProj I.D (σ w)) = w := by
  classical
  have hpos := rmin_pos_iff I.P.L2_pos I.P.L3_pos I.P.LT_pos
  have hmem : toE6.symm z ∈ Hcirc := (hpos _).1 (lt_trans I.P.R_pos hz)
  set b : HcircOpens := ⟨toE6.symm z, hmem⟩ with hb
  obtain ⟨U, hU, s, hs, hsec⟩ := I.D.local_section b
  have hcont : Continuous (fun w : E6 => rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm w)) :=
    (continuous_rmin I.P.L2_pos I.P.L3_pos I.P.LT_pos).comp continuous_toE6_symm
  set Ω : Set E6 := {w | I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm w)} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt continuous_const hcont
  have hΩH : ∀ w ∈ Ω, toE6.symm w ∈ Hcirc := fun w hw => (hpos _).1 (lt_trans I.P.R_pos hw)
  let g : E6 → HcircOpens := fun w => if h : toE6.symm w ∈ Hcirc then ⟨toE6.symm w, h⟩ else b
  have hgval : ∀ w ∈ Ω, ((g w : HcircOpens) : H) = toE6.symm w := fun w hw => by
    simp only [g, dif_pos (hΩH w hw)]
  have hgs : ∀ w ∈ Ω, ContMDiffAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) ∞ g w := fun w hw => by
    rw [← ContMDiffAt.subtypeVal_comp_iff HcircOpens g w]
    refine (contMDiff_toE6_symm.contMDiffAt (x := w)).congr_of_eventuallyEq ?_
    filter_upwards [hΩo.mem_nhds hw] with w' hw' using hgval w' hw'
  have hgc : ContinuousOn g Ω := fun w hw => (hgs w hw).continuousAt.continuousWithinAt
  set W : Set E6 := Ω ∩ g ⁻¹' (interior U) with hW
  have hWo : IsOpen W := hgc.isOpen_inter_preimage hΩo isOpen_interior
  have hzΩ : z ∈ Ω := hz
  have hgz : g z = b := by simp only [g, dif_pos hmem, hb]
  have hzW : z ∈ W := ⟨hzΩ, by rw [mem_preimage, hgz]; exact mem_interior_iff_mem_nhds.2 hU⟩
  let σ0 : E6 → I.D.P := fun w => s (g w)
  have hσ0 : ContMDiffOn 𝓘(ℝ, E6) 𝓘₇ ∞ σ0 W := by
    refine (hs.mono interior_subset).comp (fun w hw => (hgs w hw.1).contMDiffWithinAt) ?_
    intro w hw; exact hw.2
  have hσ0p : ∀ w ∈ W, I.D.proj (σ0 w) = g w := fun w hw => hsec _ (interior_subset hw.2)
  have hσr : ∀ w ∈ W, I.P.R < rTot I.D (σ0 w) := fun w hw => by
    simp only [rTot, hσ0p w hw, hgval w hw.1]; exact hw.1
  let σ : E6 → BulkCover I.D := fun w => if h : I.P.R < rTot I.D (σ0 w) then ⟨σ0 w, h⟩ else p0
  have hσv : ∀ w ∈ W, (σ w).1 = σ0 w := fun w hw => by simp only [σ, dif_pos (hσr w hw)]
  refine ⟨W, hWo, hzW, σ, ?_, ?_⟩
  · intro w hw
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [← ContMDiffAt.subtypeVal_comp_iff (bulkCoverOpens I.D) σ w]
    refine ((hσ0.contMDiffAt (hWo.mem_nhds hw))).congr_of_eventuallyEq ?_
    filter_upwards [hWo.mem_nhds hw] with w' hw' using hσv w' hw'
  · intro w hw
    have : bulkProj I.D (σ w) = toE6.symm w := by
      show ((I.D.proj (σ w).1 : HcircOpens) : H) = _
      rw [hσv w hw, hσ0p w hw, hgval w hw.1]
    rw [this]; simp

/-- The vector of `ℝ⁷` with first six coordinates `z` and last coordinate `t`. -/
noncomputable def vbxMk (z : E6) (t : ℝ) : E7 :=
  E7.ofFun (fun i => if h : (i : ℕ) < 6 then z ⟨i, h⟩ else t)

theorem vbxMk_first6 (z : E6) (t : ℝ) : first6' (vbxMk z t) = z := by
  ext i
  simp [first6', vbxMk]

theorem vbxMk_coord6 (z : E6) (t : ℝ) : E7.coord 6 (vbxMk z t) = t := by
  simp [vbxMk]

theorem vbx_e7_ext {x y : E7} (h1 : first6' x = first6' y) (h2 : E7.coord 6 x = E7.coord 6 y) : x = y := by
  refine E7.ext fun i => ?_
  refine Fin.lastCases h2 (fun j => ?_) i
  have := congrArg (fun w : E6 => w j) h1
  simpa [first6'] using this

theorem vbx_first6_add (x : E7) (s : ℝ) : first6' (x + s • E7.e 6) = first6' x := by
  ext i
  simp only [first6', E7.coord_add, E7.coord_smul, E7.coord_e]
  have : (i.castSucc : Fin 7) ≠ 6 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp [this]

theorem vbx_coord6_add (x : E7) (s : ℝ) : E7.coord 6 (x + s • E7.e 6) = E7.coord 6 x + s := by
  simp

/-- Rotation of the bulk cover by `t`. -/
noncomputable def vbxRot (I : ConstructionInput) (t : ℝ) (q : BulkCover I.D) : BulkCover I.D := dblFib I q 1 t

theorem vbxRot_val (I : ConstructionInput) (t : ℝ) (q : BulkCover I.D) :
    (vbxRot I t q).1 = I.D.rot (t * 1) q.1 := rfl

theorem vbxRot_smooth (I : ConstructionInput) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ ∞ (fun x : ℝ × BulkCover I.D => vbxRot I x.1 x.2) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ ∞ (fun x : ℝ × BulkCover I.D => I.D.rot (x.1 * 1) x.2.1) :=
    I.D.rot_smooth_joint.comp (f := fun x : ℝ × BulkCover I.D => (x.1 * 1, x.2.1))
      ((contMDiff_fst.mul contMDiff_const).prodMk (contMDiff_subtypeVal.comp contMDiff_snd))
  exact (ContMDiff.subtypeVal_comp_iff (bulkCoverOpens I.D) _).1 h

/-- The parametrisation of the fibre over a section `σ`: `x ↦ rot_{x₆} σ(x₁..x₆)`. -/
noncomputable def vbxF (I : ConstructionInput) (σ : E6 → BulkCover I.D) (x : E7) : BulkCover I.D :=
  vbxRot I (E7.coord 6 x) (σ (first6' x))

section Param

variable (I : ConstructionInput) {σ : E6 → BulkCover I.D} {W : Set E6} (hW : IsOpen W)
  (hσ : ContMDiffOn 𝓘(ℝ, E6) 𝓘₇ ∞ σ W) (hsec : ∀ w ∈ W, toE6 (bulkProj I.D (σ w)) = w)

include hsec in
theorem vbxF_proj {x : E7} (hx : first6' x ∈ W) : toE6 (bulkProj I.D (vbxF I σ x)) = first6' x := by
  have : bulkProj I.D (vbxF I σ x) = bulkProj I.D (σ (first6' x)) := dblFib_proj I _ _ _
  rw [this]; exact hsec _ hx

include hW hσ in
theorem vbxF_smoothAt {x : E7} (hx : first6' x ∈ W) : ContMDiffAt 𝓘₇ 𝓘₇ ∞ (vbxF I σ) x := by
  have h1 : ContMDiffAt 𝓘₇ 𝓘(ℝ, E6) ∞ (first6L : E7 → E6) x := first6L.contMDiff.contMDiffAt
  have h2 : ContMDiffAt 𝓘₇ 𝓘₇ ∞ (fun y => σ (first6' y)) x :=
    (hσ.contMDiffAt (hW.mem_nhds hx)).comp x h1
  have h3 : ContMDiffAt 𝓘₇ 𝓘(ℝ, ℝ) ∞ (fun y => E7.coord 6 y) x := (E7.coord 6).contMDiff.contMDiffAt
  have h4 : ContMDiffAt 𝓘₇ (𝓘(ℝ, ℝ).prod 𝓘₇) ∞ (fun y => (E7.coord 6 y, σ (first6' y))) x := h3.prodMk h2
  exact ((vbxRot_smooth I) (E7.coord 6 x, σ (first6' x))).comp x h4

include hsec in
theorem vbxF_inj {y y' : E7} (hy : first6' y ∈ W) (hy' : first6' y' ∈ W)
    (hd : |E7.coord 6 y - E7.coord 6 y'| < 2 * Real.pi) (h : vbxF I σ y = vbxF I σ y') : y = y' := by
  have h1 : first6' y = first6' y' := by
    rw [← vbxF_proj I hsec hy, ← vbxF_proj I hsec hy', h]
  refine vbx_e7_ext h1 ?_
  have hv : (vbxF I σ y).1 = (vbxF I σ y').1 := by rw [h]
  simp only [vbxF, vbxRot_val, mul_one, h1] at hv
  set q := (σ (first6' y')).1
  set a := E7.coord 6 y
  set a' := E7.coord 6 y'
  have h2 : I.D.rot (a - a') (I.D.rot a' q) = I.D.rot a' q := by
    rw [← I.D.rot_add, sub_add_cancel, hv]
  obtain ⟨n, hn⟩ := I.D.rot_free _ _ h2
  have hpi := Real.pi_pos
  have hn0 : n = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
      exact_mod_cast this
    have h3 : |a - a'| = 2 * Real.pi * |(n : ℝ)| := by
      rw [hn, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
    nlinarith
  rw [hn0] at hn
  simpa using (sub_eq_zero.1 (by simpa using hn))

include hW hσ in
theorem vbxF_theta {x : E7} (hx : first6' x ∈ W) :
    atPoint (thetaCover I.D).val (vbxF I σ x) ![mfderiv 𝓘₇ 𝓘₇ (vbxF I σ) x (E7.e 6)] = I.P.gs := by
  set p : BulkCover I.D := vbxF I σ x with hp
  let γ : ℝ → E7 := fun s => x + s • E7.e 6
  have hγ0 : γ 0 = x := by simp [γ]
  have hfun : (fun s => vbxF I σ (γ s)) = dblFib I p 1 := by
    funext s
    refine Subtype.ext ?_
    simp only [vbxF, γ, vbx_first6_add, vbx_coord6_add, dblFib_val, vbxRot_val, hp]
    rw [← I.D.rot_add]
    congr 1
    ring
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₇ γ 0 :=
    (show ContDiff ℝ ∞ γ from contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.mdifferentiableAt (by simp)
  have hFd : MDifferentiableAt 𝓘₇ 𝓘₇ (vbxF I σ) (γ 0) := by
    rw [hγ0]; exact (vbxF_smoothAt I hW hσ hx).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (0 : ℝ) hFd hγd
  have hv : (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ γ 0 (1 : ℝ) : E7) = E7.e 6 := by
    have hd : HasDerivAt γ (E7.e 6) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const (E7.e 6)).const_add x
      rw [one_smul] at this
      exact this
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    exact (ContinuousLinearMap.toSpanSingleton_apply ℝ _ _).trans (one_smul ℝ _)
  have key : ∀ y, y = x → ∀ v : E7, (mfderiv 𝓘₇ 𝓘₇ (vbxF I σ) y (show TangentSpace 𝓘₇ y from v) : E7) =
      mfderiv 𝓘₇ 𝓘₇ (vbxF I σ) x v := by
    intro y hy; subst hy; intro v; rfl
  have e1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun s => vbxF I σ (γ s)) 0 (1 : ℝ) : E7) =
      mfderiv 𝓘₇ 𝓘₇ (vbxF I σ) (γ 0) (show TangentSpace 𝓘₇ (γ 0) from (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ γ 0 (1 : ℝ) : E7)) :=
    congrArg (fun L => (L (1 : ℝ) : E7)) hc
  have e2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun s => vbxF I σ (γ s)) 0 (1 : ℝ) : E7) = dblFibV I p 1 0 :=
    congrArg (fun F : ℝ → BulkCover I.D => (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ F 0 (1 : ℝ) : E7)) hfun
  have e3 : mfderiv 𝓘₇ 𝓘₇ (vbxF I σ) x (E7.e 6) = dblFibV I p 1 0 := by
    rw [← e2, e1, hv]
    exact (key (γ 0) hγ0 (E7.e 6)).symm.symm ▸ (key (γ 0) hγ0 (E7.e 6))
  have h0 : dblFib I p 1 0 = p := Subtype.ext (by simp [dblFib_val, I.D.rot_zero])
  have ht := dblFib_theta I p 1 0
  rw [h0] at ht
  rw [e3]
  simpa using ht

end Param

/-- The measurable equivalence `E7 ≃ ℝ × (Fin 6 → ℝ)` (last coordinate, first six coordinates). -/
noncomputable def vbxPsi : EuclideanSpace ℝ (Fin 7) ≃ᵐ ℝ × (Fin 6 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 7 → ℝ)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last 6))

theorem vbxPsi_mp : MeasurePreserving vbxPsi volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 7 => ℝ) (Fin.last 6)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 7))

/-- Product formula: the volume of `{x | x₁..₆ ∈ A, x₆ ∈ T}` is `vol A · vol T`. -/
theorem vbx_vol_prod {A : Set E6} (hA : MeasurableSet A) {T : Set ℝ} (hT : MeasurableSet T) :
    volume {x : E7 | first6' x ∈ A ∧ E7.coord 6 x ∈ T} = volume A * volume T := by
  set A' : Set (Fin 6 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 6 → ℝ)).symm '' A with hA'
  have hvA : volume A' = volume A := by
    have := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 6)).measure_preimage_equiv
      (A' : Set (Fin 6 → ℝ))
    rw [hA', MeasurableEquiv.preimage_image] at this
    exact this.symm
  have hset : {x : EuclideanSpace ℝ (Fin 7) | first6' (show E7 from x) ∈ A ∧ E7.coord 6 (show E7 from x) ∈ T} =
      vbxPsi ⁻¹' (T ×ˢ A') := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, hA', Set.mem_image]
    have e1 : (vbxPsi x).1 = E7.coord 6 (show E7 from x) := rfl
    have e2 : (vbxPsi x).2 = (MeasurableEquiv.toLp 2 (Fin 6 → ℝ)).symm (first6' (show E7 from x)) := by
      funext j
      simp only [vbxPsi]
      show x.ofLp ((Fin.last 6).succAbove j) = _
      rw [Fin.succAbove_last]
      rfl
    rw [e1, e2]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, _, h1, rfl⟩
    · rintro ⟨h2, y, hy, hyx⟩
      refine ⟨?_, h2⟩
      have := (MeasurableEquiv.toLp 2 (Fin 6 → ℝ)).symm.injective hyx
      rwa [this] at hy
  have h1 : volume {x : E7 | first6' x ∈ A ∧ E7.coord 6 x ∈ T} =
    volume {x : EuclideanSpace ℝ (Fin 7) | first6' (show E7 from x) ∈ A ∧ E7.coord 6 (show E7 from x) ∈ T} := rfl
  rw [h1, hset, vbxPsi_mp.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod, hvA, mul_comm]

/-- **`bulk_param_cover`** (statement of `VolumeBulk.bulk_param_cover`, with `first6'`). -/
theorem vbx_param_cover (I : ConstructionInput) (B : Set E6) (hB : MeasurableSet B)
    (hR : ∀ z ∈ B, I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z)) :
    ∃ (f : ℕ → E7 → BulkCover I.D) (S : ℕ → Set E7),
      (∀ n, MeasurableSet (S n)) ∧
      (∑' n, volume (S n)) = ENNReal.ofReal (2 * Real.pi) * volume B ∧
      {p : BulkCover I.D | toE6 (bulkProj I.D p) ∈ B} = ⋃ n, f n '' S n ∧
      (∀ n m x y, x ∈ S n → y ∈ S m → f n x = f m y → n = m ∧ x = y) ∧
      ∀ n, ∀ x ∈ S n, first6' x ∈ B ∧ ContMDiffAt 𝓘₇ 𝓘₇ ∞ (f n) x ∧ (∃ V ∈ 𝓝 x, InjOn (f n) V) ∧
        (∀ᶠ y in 𝓝 x, toE6 (bulkProj I.D (f n y)) = first6' y) ∧
        atPoint (thetaCover I.D).val (f n x) ![mfderiv 𝓘₇ 𝓘₇ (f n) x (E7.e 6)] = I.P.gs := by
  classical
  obtain ⟨p0⟩ := vbx_nonempty I
  -- local sections
  have hex : ∀ z : E6, ∃ (W : Set E6) (σ : E6 → BulkCover I.D), IsOpen W ∧ (z ∈ B → z ∈ W) ∧
      ContMDiffOn 𝓘(ℝ, E6) 𝓘₇ ∞ σ W ∧ ∀ w ∈ W, toE6 (bulkProj I.D (σ w)) = w := by
    intro z
    by_cases hz : z ∈ B
    · obtain ⟨W, hWo, hzW, σ, hσ, hs⟩ := vbx_sec I p0 z (hR z hz)
      exact ⟨W, σ, hWo, fun _ => hzW, hσ, hs⟩
    · exact ⟨∅, fun _ => p0, isOpen_empty, fun h => absurd h hz, contMDiffOn_empty, fun w hw => absurd hw (by simp)⟩
  choose W σ hWo hWB hσ hsec using hex
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W hWo
  obtain ⟨g, hg⟩ := (hTc.insert (0 : E6)).exists_eq_range (Set.insert_nonempty _ _)
  set Wn : ℕ → Set E6 := fun n => W (g n) with hWn
  set σn : ℕ → E6 → BulkCover I.D := fun n => σ (g n) with hσn
  have hcov : B ⊆ ⋃ n, Wn n := by
    intro z hz
    have h1 : z ∈ ⋃ i, W i := mem_iUnion.2 ⟨z, hWB z hz⟩
    rw [← hTU] at h1
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 h1
    have : i ∈ range g := by rw [← hg]; exact mem_insert_of_mem _ hi
    obtain ⟨n, rfl⟩ := this
    exact mem_iUnion.2 ⟨n, hzi⟩
  set Bn : ℕ → Set E6 := fun n => B ∩ disjointed Wn n with hBn
  have hBnm : ∀ n, MeasurableSet (Bn n) := fun n =>
    hB.inter (MeasurableSet.disjointed (fun m => (hWo (g m)).measurableSet) n)
  have hBnd : Pairwise (Function.onFun Disjoint Bn) := fun n m hnm =>
    (disjoint_disjointed Wn hnm).mono inter_subset_right inter_subset_right
  have hBnW : ∀ n, Bn n ⊆ Wn n := fun n => inter_subset_right.trans (disjointed_le Wn n)
  have hBnU : ⋃ n, Bn n = B := by
    rw [← inter_iUnion, iUnion_disjointed]
    exact inter_eq_left.2 hcov
  let S : ℕ → Set E7 := fun n => {x | first6' x ∈ Bn n ∧ E7.coord 6 x ∈ Ico 0 (2 * Real.pi)}
  have hcont1 : Continuous first6' := first6L.continuous
  have hcont6 : Continuous (fun x : E7 => E7.coord 6 x) := (E7.coord 6).continuous
  refine ⟨fun n => vbxF I (σn n), S, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hcont1.measurable (hBnm n)).inter (hcont6.measurable measurableSet_Ico)
  · have : ∀ n, volume (S n) = volume (Bn n) * ENNReal.ofReal (2 * Real.pi) := fun n => by
      rw [vbx_vol_prod (hBnm n) measurableSet_Ico, Real.volume_Ico, sub_zero]
    simp_rw [this]
    rw [ENNReal.tsum_mul_right, ← measure_iUnion hBnd hBnm, hBnU, mul_comm]
  · -- cover
    ext p
    constructor
    · intro hp
      set z : E6 := toE6 (bulkProj I.D p) with hz
      have hzB : z ∈ B := hp
      have hzn : z ∈ ⋃ n, Bn n := by rw [hBnU]; exact hzB
      obtain ⟨n, hn⟩ := mem_iUnion.1 hzn
      have hzW : z ∈ Wn n := hBnW n hn
      set q : BulkCover I.D := σn n z with hq
      have hqz : toE6 (bulkProj I.D q) = z := hsec (g n) z hzW
      have hproj : I.D.proj q.1 = I.D.proj p.1 := by
        have h1 : bulkProj I.D q = bulkProj I.D p := toE6.injective (hqz.trans hz.symm ▸ rfl)
        exact Subtype.ext (by simpa [bulkProj] using h1)
      obtain ⟨t, ht⟩ := I.D.fibre_orbit q.1 p.1 hproj
      have hpi : 0 < 2 * Real.pi := by positivity
      set t' := toIcoMod hpi 0 t with ht'
      have hmem : t' ∈ Ico 0 (2 * Real.pi) := by
        have := toIcoMod_mem_Ico hpi 0 t
        rwa [zero_add] at this
      have h1 : t = t' + (toIcoDiv hpi 0 t : ℝ) * (2 * Real.pi) := by
        have := self_sub_toIcoMod hpi 0 t
        rw [zsmul_eq_mul] at this
        linarith
      have hpq : p.1 = I.D.rot t' q.1 := by
        rw [ht]; conv_lhs => rw [h1]
        rw [I.D.rot_add, rot_int_mul_two_pi]
      refine mem_iUnion.2 ⟨n, vbxMk z t', ⟨?_, ?_⟩, ?_⟩
      · rw [vbxMk_first6]; exact hn
      · rw [vbxMk_coord6]; exact hmem
      · refine Subtype.ext ?_
        simp only [vbxF, vbxMk_first6, vbxMk_coord6, vbxRot_val, mul_one]
        exact hpq.symm
    · intro hp
      obtain ⟨n, x, ⟨hxB, h6⟩, rfl⟩ := mem_iUnion.1 hp
      show toE6 (bulkProj I.D (vbxF I (σn n) x)) ∈ B
      rw [vbxF_proj I (hsec (g n)) (hBnW n hxB)]
      exact hxB.1
  · -- joint injectivity
    intro n m x y hx hy hxy
    have hpx : toE6 (bulkProj I.D (vbxF I (σn n) x)) = first6' x :=
      vbxF_proj I (hsec (g n)) (hBnW n hx.1)
    have hpy : toE6 (bulkProj I.D (vbxF I (σn m) y)) = first6' y :=
      vbxF_proj I (hsec (g m)) (hBnW m hy.1)
    have hxy' : vbxF I (σn n) x = vbxF I (σn m) y := hxy
    have h1 : first6' x = first6' y := by
      rw [← hpx, ← hpy, hxy']
    have hnm : n = m := by
      by_contra hne
      exact (Set.disjoint_left.1 (hBnd hne)) hx.1 (h1 ▸ hy.1)
    subst hnm
    refine ⟨rfl, vbxF_inj I (hsec (g n)) (hBnW n hx.1) (hBnW n hy.1) ?_ hxy⟩
    rw [abs_sub_lt_iff]
    constructor <;> linarith [hx.2.1, hx.2.2, hy.2.1, hy.2.2]
  · -- local properties
    intro n x hx
    have hxW : first6' x ∈ Wn n := hBnW n hx.1
    have hWo' : IsOpen (first6' ⁻¹' Wn n) := (hWo (g n)).preimage hcont1
    refine ⟨hx.1.1, vbxF_smoothAt I (hWo (g n)) (hσ (g n)) hxW, ?_, ?_, ?_⟩
    · refine ⟨first6' ⁻¹' Wn n ∩ {y | |E7.coord 6 y - E7.coord 6 x| < Real.pi}, ?_, ?_⟩
      · refine (hWo'.inter (isOpen_lt (continuous_abs.comp (hcont6.sub continuous_const))
          continuous_const)).mem_nhds ⟨hxW, by simpa using Real.pi_pos⟩
      · intro y hy y' hy' h
        refine vbxF_inj I (hsec (g n)) hy.1 hy'.1 ?_ h
        have h2 : |E7.coord 6 y - E7.coord 6 x| < Real.pi := hy.2
        have h3 : |E7.coord 6 y' - E7.coord 6 x| < Real.pi := hy'.2
        have := abs_sub_lt_iff.1 h2
        have := abs_sub_lt_iff.1 h3
        rw [abs_sub_lt_iff]
        constructor <;> linarith [Real.pi_pos]
    · filter_upwards [hWo'.mem_nhds hxW] with y hy using vbxF_proj I (hsec (g n)) hy
    · exact vbxF_theta I (hWo (g n)) (hσ (g n)) hxW

end Approx
end EinsteinSmallDiameter
