import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux4Plus2
import EinsteinSmallDiameter.Approx.DiamPartsAux6

/-!
# `prod_coframe_band'`: the local-lift comparison

`asm_core`: for any local lift `ℓ` of `ν_F` through the quotient, `coframeSq (ℓ q) (dℓ (d(n,endMap)(a,d)))` equals
`coframeSq (lift (n,z)) (d lift (a,d))`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set

namespace EinsteinSmallDiameter
namespace Approx
namespace PcbPlus

open Construction Existence Nil AHEndModel AHEndAux
open Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

open Classical in
/-- `(n, z) ↦ (n, endMap z)` as a map into the core cover (junk value `q` where it lemmas the cover). -/
noncomputable def psiMap (I : ConstructionInput) (q : CoreCover I.P I.AH) (x : E3 × C2) : CoreCover I.P I.AH :=
  if h : endProd I.AH x ∈ coreCoverOpens I.P I.AH then ⟨endProd I.AH x, h⟩ else q

open Classical in
/-- `x ↦ lift F x` as a map into the bulk cover (junk value `p₀` where it lemmas the cover). -/
noncomputable def ppMap (I : ConstructionInput) (Fm : Fam) (p₀ : BulkCover I.D) (x : E3 × C2) : BulkCover I.D :=
  if h : I.N.lift Fm x ∈ bulkCoverOpens I.D then ⟨I.N.lift Fm x, h⟩ else p₀

theorem asm_core (I : ConstructionInput) (Fm : Fam) (q : CoreCover I.P I.AH)
    (U : Set (CoreCover I.P I.AH)) (ℓ : CoreCover I.P I.AH → BulkCover I.D)
    (hU : IsOpen U) (hqU : q ∈ U) (hℓ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ ℓ U)
    (hν : ∀ q' ∈ U, I.N.ν Fm q' = Quotient.mk _ (ℓ q'))
    (z₀ : C2) (hz : q.1.2 = I.AH.endMap z₀) (hz1 : I.AH.R₁ < sqNorm z₀)
    (hR : I.P.R < I.P.gs * sqNorm z₀) (hr1 : I.P.gs * sqNorm z₀ < I.P.r1)
    (p₀ : BulkCover I.D) (hp₀ : p₀.1 = I.N.lift Fm (q.1.1, z₀)) (u : E3 × C2) :
    coframeSq (ℓ q) (mfderiv 𝓘₇ 𝓘₇ ℓ q (e37 (u.1, mfderiv 𝓘(ℝ, C2) 𝓘₄ I.AH.endMap z₀ u.2))) =
      coframeSq p₀ (mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (q.1.1, z₀) u) := by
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
  have hstep : mfderiv 𝓘₇ 𝓘₇ ℓ q (e37 (u.1, mfderiv 𝓘(ℝ, C2) 𝓘₄ I.AH.endMap z₀ u.2)) =
      mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (ℓ ∘ Ψ) x₀ u := by
    rw [← hΨd u]
    have h1 := hpt q hΨx₀ (mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ Ψ x₀ u)
    refine h1.symm.trans ?_
    exact congrArg (fun L => L u) hchain.symm
  rw [hstep, hder u, hqx]
  refine (coframeSq_deck I g (Pp x₀) (mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ Pp x₀ u)).trans ?_
  calc coframeSq (Pp x₀) (mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ Pp x₀ u)
      = coframeSq (Pp x₀) (mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) x₀ u) := by rw [hPd u]
    _ = coframeSq p₀ (mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) x₀ u) := by rw [hPpx₀]


theorem pullMetric_congr (A1 A2 : AtiyahHitchinData) (h : A1 = A2) (z : C2) (a b : Fin 4) :
    pullMetric A1.endMap z a b = pullMetric A2.endMap z a b := by
  subst h; rfl

/-- the gluing scale: `g_s π (N + N₁) = 3 L_T / 2`. -/
theorem gs_scale {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N₁ : ℕ)
    (hL2 : ∀ N, (Is N).P.L2 ^ 2 = 5 / 3 * ((N + N₁ : ℕ) : ℝ) * (Is N).P.LT ^ 2) (N : ℕ) (hN : 0 < N + N₁) :
    (Is N).P.gs * (Real.pi * ((N + N₁ : ℕ) : ℝ)) = 3 * (Is N).P.LT / 2 := by
  have h1 := hI.gs_eq N
  have h2 := hI.L2_eq_L3 N
  have h3 := hL2 N
  have hLT := (Is N).P.LT_pos
  have hl := (Is N).P.L2_pos
  have hNpos : (0 : ℝ) < ((N + N₁ : ℕ) : ℝ) := by exact_mod_cast hN
  have hπ := Real.pi_pos
  unfold Scales.mt at h1
  rw [h1, ← h2]
  have hl2 : (Is N).P.L2 * (Is N).P.L2 = 5 / 3 * ((N + N₁ : ℕ) : ℝ) * (Is N).P.LT ^ 2 := by rw [← h3]; ring
  field_simp
  rw [h3]
  ring

theorem pcb_gprod_AH (P : Params) (AH : AtiyahHitchinData) (q : CoreCover P AH) (a' : E3)
    (w' : TangentSpace 𝓘₄ q.1.2) :
    Assembly.formInner (atPoint (phiProd P AH) q) (e37 (a', w')) (e37 (a', w')) =
      ‖dpaLam P q.1.1 a'‖ ^ 2 + P.gs ^ 2 * ‖w'‖ ^ 2 :=
  pcb_gprod_apply P (Construction.AHEndFacts.coreYOfEnd AH) q a' w'

/-- the Riemannian norm of a tangent vector of `Y` (explicitly typed, so that the right instance is used). -/
noncomputable def tnorm (AH : AtiyahHitchinData) (y : AH.Y) (v : TangentSpace 𝓘₄ y) : ℝ := ‖v‖

theorem tangent_norm_congr (AH : AtiyahHitchinData) {y y' : AH.Y} (h : y = y') (v : E4) :
    tnorm AH y v = tnorm AH y' v := by
  subst h; rfl

set_option maxHeartbeats 800000 in
/-- The pointwise comparison for one construction input (`prod_coframe_band'`, assembly). -/
theorem pcb_pointwise (I : ConstructionInput) (Yc : CoreY) (hAH : I.AH = Yc.ah) (C4 : ℝ)
    (h4 : ∀ (Fm : Fam) (n : E3) (z : C2), 2 * Yc.ah.R₁ < sqNorm z →
      I.P.gs * sqNorm z < 2 * Scales.rc I.P → ∀ (a : E3) (d : C2),
      let P := I.P
      let p : E3 × E3 := (n, P.gs • Xt z)
      let u : E3 × E3 := (a, P.gs • fderiv ℝ Xt z d)
      let Q₁ := ∑ c : Fin 6, (Curv.eLin P (chartF P Fm p.1 p.2) c (fderiv ℝ (Construction.PrequantumCert.npd6C P Fm) p u)) ^ 2 +
        (P.gs * theta z d + I.N.A Fm p u) ^ 2
      let Q₂ := ‖dpaLam P n a‖ ^ 2 + P.gs ^ 2 *
        ∑ a' : Fin 4, ∑ b : Fin 4, pullMetric (Yc.ah).endMap z a' b * ucoord a' d * ucoord b d
      C4⁻¹ * Q₁ ≤ Q₂ ∧ Q₂ ≤ C4 * Q₁)
    (R₁f K : ℝ) (hK1 : 2 * Yc.ah.R₁ ≤ K) (hK2 : R₁f ≤ K) (hK3 : K < 2 * R₁f) (hRK : I.P.R = R₁f * I.P.gs)
    (hbig : 16 * I.P.gs * K < I.P.LT) (hR1f : Yc.ah.R₁ < R₁f) (hr1eq : I.P.r1 = I.P.LT / 4)
    (F : Fam) (q : CoreCover I.P I.AH) (U : Set (CoreCover I.P I.AH)) (ℓ : CoreCover I.P I.AH → BulkCover I.D)
    (hU : IsOpen U) (hqU : q ∈ U) (hℓ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ ℓ U)
    (hν : ∀ q' ∈ U, I.N.ν F q' = Quotient.mk _ (ℓ q'))
    (hb1 : min (2 * I.P.R) (I.P.LT / 16) ≤ I.P.gs * I.AH.r q.1.2) (w : E7) :
    C4⁻¹ * coframeSq (ℓ q) (mfderiv 𝓘₇ 𝓘₇ ℓ q w) ≤
        Assembly.formInner (atPoint (phiProd I.P I.AH) q) w w ∧
      Assembly.formInner (atPoint (phiProd I.P I.AH) q) w w ≤
        C4 * coframeSq (ℓ q) (mfderiv 𝓘₇ 𝓘₇ ℓ q w) := by
  have hRc := Yc.ah.two_lt_R₁
  have hgs0 := I.P.gs_pos
  have hLT := I.P.LT_pos
  have hK0 : 0 < K := by linarith
  set r : ℝ := I.AH.r q.1.2 with hr
  have hKr : K < r := by
    rcases le_total (2 * I.P.R) (I.P.LT / 16) with h | h
    · rw [min_eq_left h, hRK] at hb1
      have h1 : 2 * R₁f * I.P.gs ≤ r * I.P.gs := by linarith
      have := le_of_mul_le_mul_right h1 hgs0
      linarith
    · rw [min_eq_right h] at hb1
      have h6 : K * (16 * I.P.gs) < r * (16 * I.P.gs) := by nlinarith
      have := lt_of_mul_lt_mul_right h6 (by positivity)
      linarith
  have hz2 : 2 * Yc.ah.R₁ < r := lt_of_le_of_lt hK1 hKr
  have hR1r : I.AH.R₁ < r := by rw [hAH]; linarith
  obtain ⟨z₀, hz1, hz⟩ := I.AH.endMap_surj q.1.2 hR1r
  have hsq : sqNorm z₀ = r := by
    rw [hr, ← hz]; exact (I.AH.r_endMap z₀ hz1).symm
  have hr1 : I.P.gs * sqNorm z₀ < I.P.r1 := by rw [hsq]; exact q.2
  have hRlt : I.P.R < I.P.gs * sqNorm z₀ := by
    rw [hsq, hRK]
    have : R₁f < r := lt_of_le_of_lt hK2 hKr
    nlinarith
  obtain ⟨p₀, hp₀, hνp⟩ := I.N.nu_lift F q z₀ hz.symm hz1 hRlt
  have hx₀tube : ((q.1.1, z₀) : E3 × C2) ∈ tubeDom I.P := ⟨by linarith, hr1⟩
  -- surjectivity of `d endMap`
  obtain ⟨e, he⟩ := (I.AH.endMap_localDiffeo ⟨z₀, hz1⟩).isInvertible_mfderiv (by simp)
  set aw : E3 × E4 := e37.symm w with haw
  have hw : w = e37 (aw.1, aw.2) := (e37.apply_symm_apply w).symm
  set d : C2 := e.symm aw.2 with hd
  have hMd : mfderiv 𝓘(ℝ, C2) 𝓘₄ I.AH.endMap z₀ d = aw.2 := by
    have := congrArg (fun L => L d) he
    exact this.symm.trans (e.apply_symm_apply _)
  have hL := asm_core I F q U ℓ hU hqU hℓ hν z₀ hz.symm hz1 hRlt hr1 p₀ hp₀ (aw.1, d)
  have hB := bridge I F (q.1.1, z₀) hx₀tube p₀ hp₀ (aw.1, d)
  have hcoef : coframeSq (ℓ q) (mfderiv 𝓘₇ 𝓘₇ ℓ q w) =
      ∑ c : Fin 6, (Curv.eLin I.P (chartF I.P F q.1.1 (I.P.gs • Xt z₀)) c
        (fderiv ℝ (Construction.PrequantumCert.npd6C I.P F) (q.1.1, I.P.gs • Xt z₀)
          (aw.1, I.P.gs • fderiv ℝ Xt z₀ d))) ^ 2 +
      (I.P.gs * theta z₀ d + I.N.A F (q.1.1, I.P.gs • Xt z₀) (aw.1, I.P.gs • fderiv ℝ Xt z₀ d)) ^ 2 := by
    rw [← hB, ← hL]
    simp only [hMd]
    rw [← hw]
  have hnorm : tnorm I.AH q.1.2 aw.2 ^ 2 =
      ∑ a' : Fin 4, ∑ b : Fin 4, pullMetric Yc.ah.endMap z₀ a' b * ucoord a' d * ucoord b d := by
    have e1 : tnorm I.AH q.1.2 aw.2 = tnorm I.AH (I.AH.endMap z₀) aw.2 :=
      tangent_norm_congr I.AH hz.symm aw.2
    have e2 : tnorm I.AH (I.AH.endMap z₀) aw.2 ^ 2 =
        tnorm I.AH (I.AH.endMap z₀) (mfderiv 𝓘(ℝ, C2) 𝓘₄ I.AH.endMap z₀ d) ^ 2 :=
      congrArg (fun v : TangentSpace 𝓘₄ (I.AH.endMap z₀) => tnorm I.AH (I.AH.endMap z₀) v ^ 2) hMd.symm
    have e3 : tnorm I.AH (I.AH.endMap z₀) (mfderiv 𝓘(ℝ, C2) 𝓘₄ I.AH.endMap z₀ d) ^ 2 =
        normSqP (pullMetric I.AH.endMap) z₀ (fun a ↦ ucoord a d) :=
      Phi1RR2.endMap_norm_sq I.AH z₀ d
    rw [e1] at *
    refine ((congrArg (· ^ 2) e1).trans (e2.trans e3)).trans ?_
    show ∑ a' : Fin 4, ∑ b : Fin 4, pullMetric I.AH.endMap z₀ a' b * ucoord a' d * ucoord b d = _
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [pullMetric_congr _ _ hAH]
  have hform : Assembly.formInner (atPoint (phiProd I.P I.AH) q) w w =
      ‖dpaLam I.P q.1.1 aw.1‖ ^ 2 + I.P.gs ^ 2 *
        ∑ a' : Fin 4, ∑ b : Fin 4, pullMetric Yc.ah.endMap z₀ a' b * ucoord a' d * ucoord b d := by
    have h1 := pcb_gprod_AH I.P I.AH q aw.1 aw.2
    rw [hw, ← hnorm]
    exact h1
  have hgz : I.P.gs * sqNorm z₀ < 2 * Scales.rc I.P := by
    have : 2 * Scales.rc I.P = I.P.LT / 4 := by unfold Scales.rc; ring
    rw [this, ← hr1eq]; exact hr1
  have h := h4 F q.1.1 z₀ (by rw [hsq]; exact hz2) hgz aw.1 d
  dsimp only at h
  rw [hcoef, hform]
  exact h

variable {Is : ℕ → ConstructionInput}

/-- **`prod_coframe_band'`, the conclusion `ProdCoframeSpec Is` spelled out.** -/
theorem pcb_final (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ (C N₀ : ℝ), 1 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (F : Fam) (q : CoreCover (Is N).P (Is N).AH)
      (U : Set (CoreCover (Is N).P (Is N).AH)) (ℓ : CoreCover (Is N).P (Is N).AH → BulkCover (Is N).D),
      IsOpen U → q ∈ U → ContMDiffOn 𝓘₇ 𝓘₇ ∞ ℓ U →
      (∀ q' ∈ U, (Is N).N.ν F q' = Quotient.mk _ (ℓ q')) →
      min (2 * (Is N).P.R) ((Is N).P.LT / 16) ≤ (Is N).P.gs * (Is N).AH.r q.1.2 →
      (Is N).P.gs * (Is N).AH.r q.1.2 ≤ 2 * Scales.rc (Is N).P → ∀ w : E7,
        C⁻¹ * coframeSq (ℓ q) (mfderiv 𝓘₇ 𝓘₇ ℓ q w) ≤
          Assembly.formInner (atPoint (phiProd (Is N).P (Is N).AH) q) w w ∧
        Assembly.formInner (atPoint (phiProd (Is N).P (Is N).AH) q) w w ≤
          C * coframeSq (ℓ q) (mfderiv 𝓘₇ 𝓘₇ ℓ q w) := by
  obtain ⟨C4, N4, hC4, h4⟩ := pcb_end_band' hI hF Yc hY
  obtain ⟨R₁f, hR₁f, hRN⟩ := hI.R_eq
  obtain ⟨N₁, hL2⟩ := hI.L2_sq
  have hRc := Yc.ah.two_lt_R₁
  set K : ℝ := max (2 * Yc.ah.R₁) R₁f with hK
  have hK1 : 2 * Yc.ah.R₁ ≤ K := le_max_left _ _
  have hK2 : R₁f ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  refine ⟨C4, max (N4 : ℝ) (8 * K + 1), hC4, fun N hN F q U ℓ hU hqU hℓ hν hb1 _ w => ?_⟩
  have hN4 : N4 ≤ N := by
    have := (le_max_left _ _).trans hN
    exact_mod_cast this
  have hN8 : 8 * K + 1 ≤ (N : ℝ) := (le_max_right _ _).trans hN
  have hAH : (Is N).AH = Yc.ah := hY N
  have hRK : Yc.ah.R₁ < R₁f := by
    have h := (Is N).hR
    rw [hRN N, hAH] at h
    have := (Is N).P.gs_pos
    nlinarith
  have hK3 : K < 2 * R₁f := by
    rcases max_cases (2 * Yc.ah.R₁) R₁f with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hK, h] <;> linarith
  have hNpos : 0 < N + N₁ := by
    have : (0 : ℝ) < N := by linarith
    have : 0 < N := by exact_mod_cast this
    omega
  have hgs : (Is N).P.gs * (Real.pi * ((N + N₁ : ℕ) : ℝ)) = 3 * (Is N).P.LT / 2 :=
    gs_scale hI N₁ hL2 N hNpos
  have hgs0 := (Is N).P.gs_pos
  have hπ3 := Real.pi_gt_three
  have hNN : (N : ℝ) ≤ ((N + N₁ : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg N₁ : (0 : ℝ) ≤ N₁)]
  have hbig : 16 * (Is N).P.gs * K < (Is N).P.LT := by
    have h24 : 24 * K < Real.pi * ((N + N₁ : ℕ) : ℝ) := by nlinarith
    have : (Is N).P.gs * (24 * K) < (Is N).P.gs * (Real.pi * ((N + N₁ : ℕ) : ℝ)) :=
      mul_lt_mul_of_pos_left h24 hgs0
    nlinarith [(Is N).P.LT_pos]
  exact pcb_pointwise (Is N) Yc hAH C4 (h4 N hN4) R₁f K hK1 hK2 hK3 (hRN N) hbig hRK (hI.r1_eq N) F q U ℓ hU hqU hℓ hν hb1 w

end PcbPlus
end Approx
end EinsteinSmallDiameter
