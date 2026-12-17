import EinsteinSmallDiameter.Approx.VerifyAuxK2
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph

/-!
# Helpers for `exists_kernelForms`, part 3

`kTh i j = θ̃∧eⁱ∧eʲ`, `kE i j k = eⁱ∧eʲ∧eᵏ` on the bulk cover are smooth and invariant under `g•` for `g ∈ Π̂`
when the signs satisfy the relations of `SignRel`; `kernel_of_cover` descends such a form, multiplied by the
cut-off `1 − χ(r/2R)`, to `M` along the local diffeomorphism `bulkMap`.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter
namespace Approx
open Construction Nil Existence

section Cover4

variable {P : Params} {F : TauCeti.SmoothForm 𝓘(ℝ, E6) HcircOpens ℝ 2} (D : BulkDatum P F)

/-- `θ̃ ∧ e^i ∧ e^j` on the bulk cover. -/
noncomputable def kTh (i j : Fin 6) : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover D) ℝ 3 :=
  TauCeti.RoughForm.wedge (thetaCover D).val
    (TauCeti.RoughForm.wedge (coframeCover D i) (coframeCover D j))

/-- `e^i ∧ e^j ∧ e^k` on the bulk cover. -/
noncomputable def kE (i j k : Fin 6) : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover D) ℝ 3 :=
  TauCeti.RoughForm.wedge (coframeCover D i)
    (TauCeti.RoughForm.wedge (coframeCover D j) (coframeCover D k))

theorem kcoframe_smooth (i : Fin 6) : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (coframeCover D i) := by
  have hb : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E6) ∞ (bulkProj D) :=
    contMDiff_subtypeVal.comp (D.proj_smooth.comp contMDiff_subtypeVal)
  have hcf : TauCeti.IsSmoothForm 𝓘(ℝ, E6) ∞ (coframe P i) := (eta_smooth i).smul _
  exact (TauCeti.SmoothForm.mpullback (bulkProj D) hb ⟨coframe P i, hcf.mem_smoothBundleForms⟩).isSmoothForm

theorem kTh_smooth (i j : Fin 6) : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (kTh D i j) :=
  (thetaCover D).isSmoothForm.wedge ((kcoframe_smooth D i).wedge (kcoframe_smooth D j))

theorem kE_smooth (i j k : Fin 6) : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (kE D i j k) :=
  (kcoframe_smooth D i).wedge ((kcoframe_smooth D j).wedge (kcoframe_smooth D k))

theorem kTh_invariant (g : Pihat) {s : Fin 6 → ℝ} (hs : EtaSigns g.1 s) (i j : Fin 6)
    (h : (((wPihat g : ℤˣ) : ℤ) : ℝ) * s i * s j = 1) :
    TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p : BulkCover D => g • p) (kTh D i j) = kTh D i j := by
  unfold kTh
  rw [TauCeti.mpullback_wedge, TauCeti.mpullback_wedge, ktheta_pull D g, kcoframe_pull D g hs,
    kcoframe_pull D g hs]
  simp only [TauCeti.RoughForm.wedge_smul_left, TauCeti.RoughForm.wedge_smul_right, smul_smul]
  rw [show s j * s i * (((wPihat g : ℤˣ) : ℤ) : ℝ) = 1 by linear_combination h, one_smul]

theorem kE_invariant (g : Pihat) {s : Fin 6 → ℝ} (hs : EtaSigns g.1 s) (i j k : Fin 6)
    (h : s i * s j * s k = 1) :
    TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p : BulkCover D => g • p) (kE D i j k) = kE D i j k := by
  unfold kE
  rw [TauCeti.mpullback_wedge, TauCeti.mpullback_wedge, kcoframe_pull D g hs, kcoframe_pull D g hs,
    kcoframe_pull D g hs]
  simp only [TauCeti.RoughForm.wedge_smul_left, TauCeti.RoughForm.wedge_smul_right, smul_smul]
  rw [show s k * s j * s i = 1 by linear_combination h, one_smul]

end Cover4


/-- **Descent of a `Π̂`-invariant smooth form of the bulk cover**, cut off by `1 − χ(r/2R)`, to `M`
(proof of `exists_kernelForms`, per kernel form). -/
theorem kernel_of_cover (I : ConstructionInput) (kf : BulkCover I.D → Existence.Alt 3)
    (kr : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3)
    (hsm : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ kr)
    (hinv : ∀ g : Pihat, TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7)
      (fun p : BulkCover I.D => g • p) kr = kr)
    (hk : ∀ p, kf p = kr p) :
    ∃ κ : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ 3, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ κ ∧
      (∀ p : BulkCover I.D, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) κ) p =
        (1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) / (2 * I.P.R))) • kf p) ∧
      ∀ x, I.rM x ≤ I.P.R → κ x = 0 := by
  classical
  set R := I.P.R with hRdef
  have hR : 0 < R := I.P.R_pos
  let fct : BulkCover I.D → ℝ := fun p ↦
    Real.smoothTransition (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) / (2 * R) - 1)
  have hfct : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ fct := kcut_contMDiff I.D
  have hcut : ∀ p, 1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) / (2 * R)) = fct p := by
    intro p; simp only [cutoff, fct]; ring
  set α : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3 := fun p ↦ fct p • kr p with hα
  have hα_sm : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ α := hsm.fun_smul hfct
  have hα_inv : ∀ g : Pihat, TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7)
      (fun p : BulkCover I.D => g • p) α = α := by
    intro g
    rw [hα, TauCeti.mpullback_fun_smul, hinv g]
    funext p
    have h1 : bulkProj I.D (g • p) = (g.1 : H → H) (bulkProj I.D p) :=
      congrFun (kbulkProj_smul I.D g) p
    have h2 : fct (g • p) = fct p := by
      simp only [fct, h1, rmin_Pihat g.2]
    simp only [h2]
  have hσf : ∀ x y : BulkCover I.D, bulkMap I x = bulkMap I y → x = y ∨ ∃ g : Pihat, g • x = y := by
    intro x y h
    have h' : (Quotient.mk _ x : Bulk I.D) = Quotient.mk _ y :=
      (OpenPartialHomeomorph.glueInl_inj (e := I.glueMap.toOpenPartialHomeomorph)).1 h
    right
    have := Quotient.exact h'.symm
    exact MulAction.mem_orbit_iff.1 this
  obtain ⟨om, hom⟩ := (IsLocalDiffeomorph.exists_mpullback_eq_iff (bulkMap_localDiffeo I) (by simp)
    (σ := fun (g : Pihat) (p : BulkCover I.D) => g • p) (fun g ↦ ksmul_mdiff I.D g)
    (fun g ↦ funext fun p ↦ bulkMap_invariant I g p) hσf (α := α)).2 hα_inv
  have hpb : ∀ p : BulkCover I.D, I.rM (bulkMap I p) =
      rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) := bulkMap_radius I
  have hpR : ∀ p : BulkCover I.D, R < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) := fun p ↦ p.2
  let κ : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ 3 := fun x ↦ if R < I.rM x then om x else 0
  have hκ0 : ∀ x, I.rM x < 2 * R → κ x = 0 := by
    intro x hx
    by_cases hxR : R < I.rM x
    · obtain ⟨p, rfl⟩ := bulkMap_onto I x hxR
      have h1 : fct p = 0 := by
        simp only [fct]
        apply Real.smoothTransition.zero_of_nonpos
        have h0 : rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) < 2 * R := by rw [← hpb p]; exact hx
        have h2 : rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) / (2 * R) < 1 := by
          rw [div_lt_one (by positivity)]; exact h0
        linarith
      have h3 : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) om p = 0 := by
        rw [congrFun hom p]; simp [hα, h1]
      have h4 : om (bulkMap I p) = 0 :=
        ((bulkMap_localDiffeo I p).mpullback_apply_eq_zero_iff (by simp)).1 h3
      simp [κ, hxR, h4]
    · simp [κ, hxR]
  refine ⟨κ, ?_, ?_, ?_⟩
  · rw [TauCeti.isSmoothForm_def]
    intro x
    by_cases hx : R < I.rM x
    · obtain ⟨p, rfl⟩ := bulkMap_onto I x hx
      have hev : ∀ᶠ y in nhds (bulkMap I p), R < I.rM y :=
        (isOpen_lt continuous_const I.rM.continuous).mem_nhds hx
      have hs := ((bulkMap_localDiffeo I p).contMDiffAt_mpullback_form_iff (m := ∞) (by simp)).1 (by rw [hom]; exact hα_sm.contMDiff p)
      refine hs.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      have hy' : R < I.rM y := hy
      simp [κ, hy']
    · have hlt : ∀ᶠ y in nhds x, I.rM y < 2 * R :=
        (isOpen_lt I.rM.continuous continuous_const).mem_nhds (by show I.rM x < 2 * R; linarith [not_lt.mp hx, hR])
      have hz := (TauCeti.IsSmoothForm.zero (I := 𝓘(ℝ, E7)) (M := I.sevenManifold.M) (F := ℝ) (k := 3)
        ∞).contMDiff x
      refine hz.congr_of_eventuallyEq ?_
      filter_upwards [hlt] with y hy
      simp [hκ0 y hy]
  · intro p
    have hpR' : R < I.rM (bulkMap I p) := by rw [hpb p]; exact hpR p
    have h1 : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) κ p =
        TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) om p := by
      ext v
      simp only [TauCeti.mpullback_apply, κ, if_pos hpR']
    show TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) κ p = _
    rw [h1, congrFun hom p, hcut p, hk p]
    rfl
  · intro x hx
    simp [κ, not_lt.2 hx]

end Approx
end EinsteinSmallDiameter
