import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux4Plus3
import EinsteinSmallDiameter.Approx.ShellSplitAux2
import EinsteinSmallDiameter.Approx.ExtGammaExtAux4

/-!
# `ExtGammaExtAux5`: `split_identity`, the manifold reduction

`split_core`: for a local lift `ℓ` of `ν_F` through the quotient and `om = ℓ^*φ_add` near `q = (n, endMap z₀)`, the form `om`
read through the end coordinates equals `φ_add` at the standard lift `lift F (n, z₀)` read through `d lift`
(deck independence, `deck_diff`, and `Π̂`-invariance of `φ_add`, `phiAdd_pihat_inv`); the proof follows `PcbPlus.asm_core`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ExtX4

open Construction Existence Nil AHEndModel AHEndAux PcbPlus
open Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem split_core (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (Fm : Fam) (q : CoreCover I.P I.AH)
    (U : Set (CoreCover I.P I.AH)) (ℓ : CoreCover I.P I.AH → BulkCover I.D)
    (hU : IsOpen U) (hqU : q ∈ U) (hℓ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ ℓ U)
    (hν : ∀ q' ∈ U, I.N.ν Fm q' = Quotient.mk _ (ℓ q'))
    (z₀ : C2) (hz : q.1.2 = I.AH.endMap z₀) (hz1 : I.AH.R₁ < sqNorm z₀)
    (hR : I.P.R < I.P.gs * sqNorm z₀) (hr1 : I.P.gs * sqNorm z₀ < I.P.r1)
    (p₀ : BulkCover I.D) (hp₀ : p₀.1 = I.N.lift Fm (q.1.1, z₀))
    (om : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ 3)
    (hom : atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ ℓ (phiAdd I)) q = atPoint om q) (u : Fin 3 → E3 × C2) :
    (atPoint om q) (fun i => e37 ((u i).1, mfderiv 𝓘(ℝ, C2) 𝓘₄ I.AH.endMap z₀ (u i).2)) =
      phiAdd I p₀ (fun i => mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (q.1.1, z₀) (u i)) := by
  set x₀ : E3 × C2 := (q.1.1, z₀) with hx₀
  have hR2 := I.AH.two_lt_R₁
  have hx₀tube : x₀ ∈ tubeDom I.P := ⟨by linarith, hr1⟩
  have hx₀R : I.AH.R₁ < sqNorm x₀.2 := hz1
  have hendx : endProd I.AH x₀ = q.1 := Prod.ext rfl hz.symm
  have hΨmem : endProd I.AH x₀ ∈ coreCoverOpens I.P I.AH := by rw [hendx]; exact q.2
  -- the map Ψ
  set Ψ := psiMap I q with hΨ
  have hΨx₀ : Ψ x₀ = q := by
    simp only [hΨ, psiMap, dif_pos hΨmem]
    exact Subtype.ext hendx
  have hcE : ContinuousAt (endProd I.AH) x₀ := (endProd_contMDiffAt I.AH x₀ hx₀R).continuousAt
  have hev1 : ∀ᶠ x in nhds x₀, endProd I.AH x ∈ coreCoverOpens I.P I.AH :=
    hcE.eventually ((coreCoverOpens I.P I.AH).isOpen.mem_nhds hΨmem)
  have hΨval : (Subtype.val ∘ Ψ) =ᶠ[nhds x₀] endProd I.AH := by
    filter_upwards [hev1] with x hx
    simp only [hΨ, psiMap, Function.comp, dif_pos hx]
  have hΨsm : ContMDiffAt 𝓘(ℝ, E3 × C2) 𝓘₇ ∞ Ψ x₀ :=
    (ContMDiffAt.subtypeVal_comp_iff (coreCoverOpens I.P I.AH) Ψ x₀).1
      ((endProd_contMDiffAt I.AH x₀ hx₀R).congr_of_eventuallyEq hΨval)
  have hΨd : ∀ w : E3 × C2, mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ Ψ x₀ w =
      e37 (w.1, mfderiv 𝓘(ℝ, C2) 𝓘₄ I.AH.endMap z₀ w.2) := by
    intro w
    have hv : MDifferentiableAt (I := 𝓘₇) (I' := 𝓘₇) (Subtype.val : CoreCover I.P I.AH → E3 × I.AH.Y) (Ψ x₀) :=
      (contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp x₀ hv (hΨsm.mdifferentiableAt (by simp))
    have h2 := congrArg (fun L => L w) h1
    have h3 := congrArg (fun L => L w) (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E3 × C2)) (I' := 𝓘₇) hΨval)
    have h4 := TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘₇) (U := coreCoverOpens I.P I.AH) (Ψ x₀)
      (mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ Ψ x₀ w)
    have h5 := endProd_mfderiv I.AH x₀ hx₀R w
    exact h4.symm.trans (h2.symm.trans (h3.trans h5))
  -- the map Pp
  have hliftsm : ContMDiffAt 𝓘(ℝ, E3 × C2) 𝓘₇ ∞ (I.N.lift Fm) x₀ :=
    (I.N.lift_smooth Fm).contMDiffAt ((isOpen_tubeDom I.P).mem_nhds hx₀tube)
  have hpmem : I.N.lift Fm x₀ ∈ bulkCoverOpens I.D := by rw [← hp₀]; exact p₀.2
  set Pp := ppMap I Fm p₀ with hPp
  have hPpx₀ : Pp x₀ = p₀ := by
    simp only [hPp, ppMap, dif_pos hpmem]
    exact Subtype.ext hp₀.symm
  have hev2 : ∀ᶠ x in nhds x₀, I.N.lift Fm x ∈ bulkCoverOpens I.D :=
    hliftsm.continuousAt.eventually ((bulkCoverOpens I.D).isOpen.mem_nhds hpmem)
  have hPval : (Subtype.val ∘ Pp) =ᶠ[nhds x₀] I.N.lift Fm := by
    filter_upwards [hev2] with x hx
    simp only [hPp, ppMap, Function.comp, dif_pos hx]
  have hPsm : ContMDiffAt 𝓘(ℝ, E3 × C2) 𝓘₇ ∞ Pp x₀ :=
    (ContMDiffAt.subtypeVal_comp_iff (bulkCoverOpens I.D) Pp x₀).1 (hliftsm.congr_of_eventuallyEq hPval)
  have hPd : ∀ w : E3 × C2, mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ Pp x₀ w = mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) x₀ w := by
    intro w
    have hv : MDifferentiableAt (I := 𝓘₇) (I' := 𝓘₇) (Subtype.val : BulkCover I.D → I.D.P) (Pp x₀) :=
      (contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp x₀ hv (hPsm.mdifferentiableAt (by simp))
    have h2 := congrArg (fun L => L w) h1
    have h3 := congrArg (fun L => L w) (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E3 × C2)) (I' := 𝓘₇) hPval)
    have h4 := TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘₇) (U := bulkCoverOpens I.D) (Pp x₀)
      (mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ Pp x₀ w)
    exact h4.symm.trans (h2.symm.trans h3)
  -- G = ℓ ∘ Ψ
  have hℓq : ContMDiffAt 𝓘₇ 𝓘₇ ∞ ℓ q := hℓ.contMDiffAt (hU.mem_nhds hqU)
  have hℓd : MDifferentiableAt 𝓘₇ 𝓘₇ ℓ (Ψ x₀) := by
    rw [hΨx₀]; exact hℓq.mdifferentiableAt (by simp)
  have hG : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘₇ (ℓ ∘ Ψ) x₀ :=
    hℓd.comp x₀ (hΨsm.mdifferentiableAt (by simp))
  have hchain := mfderiv_comp x₀ hℓd (hΨsm.mdifferentiableAt (by simp))
  have hpt : ∀ y : CoreCover I.P I.AH, Ψ x₀ = y → ∀ v : E7, mfderiv 𝓘₇ 𝓘₇ ℓ (Ψ x₀) v = mfderiv 𝓘₇ 𝓘₇ ℓ y v := by
    intro y hy; subst hy; intro v; rfl
  -- equality in the bulk
  have hev3 : ∀ᶠ x in nhds x₀, Ψ x ∈ U :=
    hΨsm.continuousAt.eventually (hU.mem_nhds (by rw [hΨx₀]; exact hqU))
  have hsn : Continuous (fun x : E3 × C2 => sqNorm x.2) := AHEndAux.sqNorm_cont.comp continuous_snd
  have hev4 : ∀ᶠ x in nhds x₀, I.AH.R₁ < sqNorm x.2 :=
    (isOpen_lt continuous_const hsn).mem_nhds hx₀R
  have hev5 : ∀ᶠ x in nhds x₀, I.P.R < I.P.gs * sqNorm x.2 :=
    (isOpen_lt continuous_const (continuous_const.mul hsn)).mem_nhds hR
  have heq : (fun x => (Quotient.mk _ ((ℓ ∘ Ψ) x) : Bulk I.D)) =ᶠ[nhds x₀] fun x => Quotient.mk _ (Pp x) := by
    filter_upwards [hev1, hev2, hev3, hev4, hev5] with x hx1 hxB hxU hxR1 hxR
    have hΨx : Ψ x = ⟨endProd I.AH x, hx1⟩ := by simp only [hΨ, psiMap, dif_pos hx1]
    obtain ⟨p, hpv, hpν⟩ := I.N.nu_lift Fm (Ψ x) x.2 (by rw [hΨx]; rfl) hxR1 hxR
    have hpx : p = Pp x := by
      apply Subtype.ext
      rw [hpv]
      simp only [hPp, ppMap, dif_pos hxB]
      rw [hΨx]
      rfl
    show Quotient.mk _ (ℓ (Ψ x)) = _
    rw [← hpx, ← hpν]
    exact (hν _ hxU).symm
  obtain ⟨g, hGx, hder⟩ := deck_diff I (ℓ ∘ Ψ) Pp x₀ hG (hPsm.mdifferentiableAt (by simp)) heq
  have hqx : ℓ q = g • Pp x₀ := by
    have : (ℓ ∘ Ψ) x₀ = ℓ q := by simp only [Function.comp, hΨx₀]
    rw [← this]; exact hGx
  have hstep' : ∀ w : E3 × C2, mfderiv 𝓘₇ 𝓘₇ ℓ q (e37 (w.1, mfderiv 𝓘(ℝ, C2) 𝓘₄ I.AH.endMap z₀ w.2)) =
      mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (ℓ ∘ Ψ) x₀ w := by
    intro w
    rw [← hΨd w]
    have h1 := hpt q hΨx₀ (mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ Ψ x₀ w)
    refine h1.symm.trans ?_
    exact congrArg (fun L => L w) hchain.symm
  rw [← hom]
  show (TauCeti.mpullback 𝓘₇ 𝓘₇ ℓ (phiAdd I)) q _ = _
  refine Eq.trans (TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘₇) ℓ (phiAdd I) q _) ?_
  simp only [hstep', hder, hqx]
  have hinv := congrArg (fun F => F (Pp x₀) (fun i => mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ Pp x₀ (u i)))
    (phiAdd_pihat_inv I h23 g)
  rw [TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘₇) (fun p : BulkCover I.D => g • p) (phiAdd I) (Pp x₀)] at hinv
  rw [hqx, hinv]
  simp only [hPd]
  rw [hPpx₀]

end ExtX4
end Approx
end EinsteinSmallDiameter
