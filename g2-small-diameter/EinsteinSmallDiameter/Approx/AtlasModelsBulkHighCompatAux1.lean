import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCompatAux1_D
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCompatAux1_Loc
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

/-!
# The angle-difference lemma `bsa_angle`

Two smooth maps `A, B` of an open convex subset `U` of a normed space into the bulk cover with
`bulkProj ∘ A = bulkProj ∘ B` differ by a smooth angle: `B = rotB α A`, with `g_s dα = B^*θ̃ − A^*θ̃`.
Proof: local part (`bsa_loc`: `vbxF` is a local diffeomorphism, `bsa_rot_theta`: the derivative identity); global part:
the unit complex number `e = exp(i α_loc)` is well defined (`rot_free`), continuous, and has a continuous logarithm on the
simply connected `U` (`Complex.exists_continuousOn_eqOn_exp_comp`); it differs from a local smooth angle by a locally
constant multiple of `2π`.
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

section
variable (I : ConstructionInput) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem bsa_rotB_add (s t : ℝ) (p : BulkCover I.D) : rotB I (s + t) p = rotB I s (rotB I t p) :=
  Subtype.ext (I.D.rot_add s t p.1)

theorem bsa_rotB_int (n : ℤ) (p : BulkCover I.D) : rotB I ((n : ℝ) * (2 * Real.pi)) p = p :=
  Subtype.ext (rot_int_mul_two_pi I.D n p.1)

theorem bsa_valid_exp {p q : BulkCover I.D} {t t' : ℝ} (h : q = rotB I t p) (h' : q = rotB I t' p) :
    ∃ n : ℤ, t = t' + n * (2 * Real.pi) := by
  have h1 : I.D.rot t p.1 = I.D.rot t' p.1 := by
    have := congrArg Subtype.val (h.symm.trans h')
    exact this
  have h2 : I.D.rot (t - t') (I.D.rot t' p.1) = I.D.rot t' p.1 := by
    rw [← I.D.rot_add, sub_add_cancel, h1]
  obtain ⟨n, hn⟩ := I.D.rot_free _ _ h2
  exact ⟨n, by linarith⟩

theorem bsa_exp_eq {t t' : ℝ} (n : ℤ) (h : t = t' + n * (2 * Real.pi)) :
    Complex.exp (t * Complex.I) = Complex.exp (t' * Complex.I) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by rw [h]; push_cast; ring⟩

theorem bsa_exp_valid {p q : BulkCover I.D} {t α : ℝ} (h : q = rotB I t p)
    (hα : Complex.exp (α * Complex.I) = Complex.exp (t * Complex.I)) : q = rotB I α p := by
  rw [Complex.exp_eq_exp_iff_exists_int] at hα
  obtain ⟨n, hn⟩ := hα
  have h1 : α = t + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  rw [h, h1, bsa_rotB_add, bsa_rotB_int]

/-- The reading of `θ̃` along a map into the bulk cover, at the level of the total space `D.P`. -/
theorem bsa_theta_read (F : E → BulkCover I.D) (x : E) (ξ : E) :
    atPoint (thetaCover I.D).val (F x) ![(mfderiv 𝓘(ℝ, E) 𝓘₇ F x ξ : E7)] =
      I.D.θ.val (F x).1 ![(mfderiv 𝓘(ℝ, E) 𝓘₇ (fun y => (F y).1) x ξ : E7)] := by
  refine (bt_theta_apply I.D (F x) _).trans ?_
  have := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (J := 𝓘(ℝ, E)) (I := 𝓘₇)
    (U := bulkCoverOpens I.D) (f := F) (x := x) ξ
  exact congrArg (fun w : E7 => I.D.θ.val (F x).1 ![w]) this.symm

theorem bsa_diff (A B : E → BulkCover I.D) (aA aB : E → ℝ) (c : E → I.D.P) (x₀ : E)
    (hdA : DifferentiableAt ℝ aA x₀) (hdB : DifferentiableAt ℝ aB x₀)
    (hcm : MDifferentiableAt 𝓘(ℝ, E) 𝓘₇ c x₀)
    (hev : ∀ᶠ x in 𝓝 x₀, (A x).1 = I.D.rot (aA x) (c x) ∧ (B x).1 = I.D.rot (aB x) (c x)) (ξ : E) :
    atPoint (thetaCover I.D).val (B x₀) ![(mfderiv 𝓘(ℝ, E) 𝓘₇ B x₀ ξ : E7)] -
        atPoint (thetaCover I.D).val (A x₀) ![(mfderiv 𝓘(ℝ, E) 𝓘₇ A x₀ ξ : E7)] =
          I.P.gs * fderiv ℝ (fun x => aB x - aA x) x₀ ξ := by
  have eA : mfderiv 𝓘(ℝ, E) 𝓘₇ (fun y => (A y).1) x₀ =
      mfderiv 𝓘(ℝ, E) 𝓘₇ (fun y => I.D.rot (aA y) (c y)) x₀ :=
    (show (fun y => (A y).1) =ᶠ[𝓝 x₀] fun y => I.D.rot (aA y) (c y) from
      hev.mono fun x hx => hx.1).mfderiv_eq
  have eB : mfderiv 𝓘(ℝ, E) 𝓘₇ (fun y => (B y).1) x₀ =
      mfderiv 𝓘(ℝ, E) 𝓘₇ (fun y => I.D.rot (aB y) (c y)) x₀ :=
    (show (fun y => (B y).1) =ᶠ[𝓝 x₀] fun y => I.D.rot (aB y) (c y) from
      hev.mono fun x hx => hx.2).mfderiv_eq
  have vA : (A x₀).1 = I.D.rot (aA x₀) (c x₀) := hev.self_of_nhds.1
  have vB : (B x₀).1 = I.D.rot (aB x₀) (c x₀) := hev.self_of_nhds.2
  rw [bsa_theta_read I B x₀ ξ, bsa_theta_read I A x₀ ξ, eA, eB, vA, vB,
    bsa_rot_theta I.D aA c x₀ hdA hcm ξ, bsa_rot_theta I.D aB c x₀ hdB hcm ξ, fderiv_fun_sub hdB hdA]
  simp only [sub_apply]
  ring

theorem bsa_local_full {U : Set E} (hUo : IsOpen U) {A B : E → BulkCover I.D}
    (hA : ContMDiffOn 𝓘(ℝ, E) 𝓘₇ ∞ A U) (hB : ContMDiffOn 𝓘(ℝ, E) 𝓘₇ ∞ B U)
    (hπ : ∀ x ∈ U, bulkProj I.D (A x) = bulkProj I.D (B x)) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ a : E → ℝ, ContDiffAt ℝ ∞ a x₀ ∧ (∀ᶠ x in 𝓝 x₀, B x = rotB I (a x) (A x)) ∧
      ∀ ξ : E, atPoint (thetaCover I.D).val (B x₀) ![(mfderiv 𝓘(ℝ, E) 𝓘₇ B x₀ ξ : E7)] -
        atPoint (thetaCover I.D).val (A x₀) ![(mfderiv 𝓘(ℝ, E) 𝓘₇ A x₀ ξ : E7)] =
          I.P.gs * fderiv ℝ a x₀ ξ := by
  have hAx : ContMDiffAt 𝓘(ℝ, E) 𝓘₇ ∞ A x₀ := (hA x₀ hx₀).contMDiffAt (hUo.mem_nhds hx₀)
  have hBx : ContMDiffAt 𝓘(ℝ, E) 𝓘₇ ∞ B x₀ := (hB x₀ hx₀).contMDiffAt (hUo.mem_nhds hx₀)
  set z : E6 := toE6 (bulkProj I.D (A x₀)) with hzdef
  have hz : I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z) := by
    have h := (A x₀).2
    have h' : I.P.R < rTot I.D (A x₀).1 := h
    have e : toE6.symm z = bulkProj I.D (A x₀) := toE6.symm_apply_apply _
    rw [e]; exact h'
  obtain ⟨W, hWo, hzW, σ, hσ, hsec⟩ := vbx_sec I (A x₀) z hz
  obtain ⟨aA, haA, hAe⟩ := bsa_loc I hWo hσ hsec hAx hzW
  have hzB : toE6 (bulkProj I.D (B x₀)) ∈ W := by rw [← hπ x₀ hx₀]; exact hzW
  obtain ⟨aB, haB, hBe⟩ := bsa_loc I hWo hσ hsec hBx hzB
  set c : E → I.D.P := fun x => (σ (toE6 (bulkProj I.D (A x)))).1 with hc
  have hev : ∀ᶠ x in 𝓝 x₀, B x = rotB I (aB x - aA x) (A x) ∧ (A x).1 = I.D.rot (aA x) (c x) ∧
      (B x).1 = I.D.rot (aB x) (c x) := by
    filter_upwards [hUo.mem_nhds hx₀, hAe, hBe] with x hxU hA' hB'
    rw [← hπ x hxU] at hB'
    have hA1 : (A x).1 = I.D.rot (aA x) (c x) := congrArg Subtype.val hA'
    have hB1 : (B x).1 = I.D.rot (aB x) (c x) := congrArg Subtype.val hB'
    refine ⟨Subtype.ext ?_, hA1, hB1⟩
    show (B x).1 = I.D.rot (aB x - aA x) (A x).1
    rw [hA1, ← I.D.rot_add, sub_add_cancel, hB1]
  refine ⟨fun x => aB x - aA x, haB.sub haA, hev.mono fun x hx => hx.1, ?_⟩
  intro ξ
  -- the common `c`
  have hg0 : ContMDiff 𝓘₇ 𝓘(ℝ, E6) ∞ (fun q : BulkCover I.D => toE6 (bulkProj I.D q)) :=
    contMDiff_toE6.comp (BulkTorsion.bt_bulkProj_smooth I.D)
  have hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E6) ∞ (fun x => toE6 (bulkProj I.D (A x))) x₀ :=
    ContMDiffAt.comp (g := fun q : BulkCover I.D => toE6 (bulkProj I.D q)) x₀ (hg0 _) hAx
  have hcm : MDifferentiableAt 𝓘(ℝ, E) 𝓘₇ c x₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘₇ ∞ (fun x => σ (toE6 (bulkProj I.D (A x)))) x₀ :=
      (hσ.contMDiffAt (hWo.mem_nhds hzW)).comp x₀ hg
    exact ((contMDiff_subtypeVal.contMDiffAt).comp x₀ h1).mdifferentiableAt (by simp)
  have hdA : DifferentiableAt ℝ aA x₀ := haA.differentiableAt (by simp)
  have hdB : DifferentiableAt ℝ aB x₀ := haB.differentiableAt (by simp)
  rw [bsa_diff I A B aA aB c x₀ hdA hdB hcm (hev.mono fun x hx => hx.2) ξ]

theorem bsa_angle {U : Set E} (hUo : IsOpen U) (hUc : Convex ℝ U) {A B : E → BulkCover I.D}
    (hA : ContMDiffOn 𝓘(ℝ, E) 𝓘₇ ∞ A U) (hB : ContMDiffOn 𝓘(ℝ, E) 𝓘₇ ∞ B U)
    (hπ : ∀ x ∈ U, bulkProj I.D (A x) = bulkProj I.D (B x)) :
    ∃ α : E → ℝ, ContDiffOn ℝ ∞ α U ∧ (∀ x ∈ U, B x = rotB I (α x) (A x)) ∧
      ∀ x ∈ U, ∀ ξ : E,
        atPoint (thetaCover I.D).val (B x) ![(mfderiv 𝓘(ℝ, E) 𝓘₇ B x ξ : E7)] -
          atPoint (thetaCover I.D).val (A x) ![(mfderiv 𝓘(ℝ, E) 𝓘₇ A x ξ : E7)] =
            I.P.gs * fderiv ℝ α x ξ := by
  classical
  rcases U.eq_empty_or_nonempty with hU0 | hne
  · exact ⟨fun _ => 0, by simp [hU0], by simp [hU0], by simp [hU0]⟩
  -- existence of valid angles and the unit complex number `e`
  have hex : ∀ x ∈ U, ∃ t : ℝ, B x = rotB I t (A x) := by
    intro x hx
    have hp : I.D.proj (A x).1 = I.D.proj (B x).1 := Subtype.ext (by simpa [bulkProj] using hπ x hx)
    obtain ⟨t, ht⟩ := I.D.fibre_orbit _ _ hp
    exact ⟨t, Subtype.ext ht⟩
  let e : E → ℂ := fun x =>
    if h : ∃ t : ℝ, B x = rotB I t (A x) then Complex.exp (h.choose * Complex.I) else 1
  have he : ∀ x t, B x = rotB I t (A x) → e x = Complex.exp (t * Complex.I) := by
    intro x t ht
    have h : ∃ t : ℝ, B x = rotB I t (A x) := ⟨t, ht⟩
    simp only [e, dif_pos h]
    obtain ⟨n, hn⟩ := bsa_valid_exp I h.choose_spec ht
    exact bsa_exp_eq n hn
  have hloc := fun x₀ (hx₀ : x₀ ∈ U) => bsa_local_full I hUo hA hB hπ hx₀
  have hecont : ContinuousOn e U := by
    intro x₀ hx₀
    obtain ⟨a, ha, hae, -⟩ := hloc x₀ hx₀
    have h1 : ContinuousAt (fun x => Complex.exp ((a x : ℂ) * Complex.I)) x₀ := by
      have : ContinuousAt a x₀ := ha.continuousAt
      fun_prop
    exact (h1.congr (hae.mono fun x hx => (he x _ hx).symm)).continuousWithinAt
  have hene : (0 : ℂ) ∉ e '' U := by
    rintro ⟨x, hx, h0⟩
    obtain ⟨t, ht⟩ := hex x hx
    rw [he x t ht] at h0
    exact Complex.exp_ne_zero _ h0
  have hsc : IsSimplyConnected U := by
    haveI := hUc.contractibleSpace hne
    exact (inferInstance : SimplyConnectedSpace U)
  obtain ⟨f, hfc, hf⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hUo hecont hene
  set α : E → ℝ := fun x => (f x).im with hα
  -- `exp (α x I) = e x`
  have hαe : ∀ x ∈ U, Complex.exp ((α x : ℂ) * Complex.I) = e x := by
    intro x hx
    obtain ⟨t, ht⟩ := hex x hx
    have h1 : Complex.exp (f x) = e x := hf hx
    have h2 : ‖Complex.exp (f x)‖ = 1 := by
      rw [h1, he x t ht]
      simpa using Complex.norm_exp_ofReal_mul_I t
    rw [Complex.norm_exp] at h2
    have h3 : (f x).re = 0 := by
      have := Real.exp_eq_one_iff (f x).re |>.1 h2
      exact this
    have h4 : f x = (α x : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hα, h3]
    rw [← h1, h4]
  have hvalid : ∀ x ∈ U, B x = rotB I (α x) (A x) := by
    intro x hx
    obtain ⟨t, ht⟩ := hex x hx
    exact bsa_exp_valid I ht (by rw [hαe x hx, he x t ht])
  -- local structure of `α`
  have hlocα : ∀ x₀ ∈ U, ∃ a : E → ℝ, ContDiffAt ℝ ∞ a x₀ ∧ (∃ k : ℝ, α =ᶠ[𝓝 x₀] fun x => a x + k) ∧
      ∀ ξ : E, atPoint (thetaCover I.D).val (B x₀) ![(mfderiv 𝓘(ℝ, E) 𝓘₇ B x₀ ξ : E7)] -
        atPoint (thetaCover I.D).val (A x₀) ![(mfderiv 𝓘(ℝ, E) 𝓘₇ A x₀ ξ : E7)] =
          I.P.gs * fderiv ℝ a x₀ ξ := by
    intro x₀ hx₀
    obtain ⟨a, ha, hae, hd⟩ := hloc x₀ hx₀
    refine ⟨a, ha, ?_, hd⟩
    -- integer shift
    have hint : ∀ x ∈ U, B x = rotB I (a x) (A x) → ∃ n : ℤ, α x = a x + n * (2 * Real.pi) := by
      intro x hx hxa
      have h1 : Complex.exp ((α x : ℂ) * Complex.I) = Complex.exp ((a x : ℂ) * Complex.I) := by
        rw [hαe x hx, he x _ hxa]
      rw [Complex.exp_eq_exp_iff_exists_int] at h1
      obtain ⟨n, hn⟩ := h1
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn
      simp at this
      linarith
    have hx0 := hae.self_of_nhds
    obtain ⟨n0, hn0⟩ := hint x₀ hx₀ hx0
    set k : ℝ := n0 * (2 * Real.pi) with hk
    refine ⟨k, ?_⟩
    have hcont : ContinuousAt (fun x => α x - a x) x₀ := by
      have h1 : ContinuousAt α x₀ := by
        have : ContinuousOn α U := fun x hx => (Complex.continuous_im.comp_continuousOn hfc) x hx
        exact this.continuousAt (hUo.mem_nhds hx₀)
      exact h1.sub ha.continuousAt
    have hnear : ∀ᶠ x in 𝓝 x₀, α x - a x ∈ Set.Ioo (α x₀ - a x₀ - Real.pi) (α x₀ - a x₀ + Real.pi) :=
      hcont.eventually (isOpen_Ioo.mem_nhds ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    filter_upwards [hUo.mem_nhds hx₀, hae, hnear] with x hxU hxa hxn
    obtain ⟨n, hn⟩ := hint x hxU hxa
    have hlt1 := hxn.1
    have hlt2 := hxn.2
    have hpi := Real.pi_pos
    have hnn : n = n0 := by
      by_contra hne'
      have : (1 : ℝ) ≤ |((n : ℝ) - n0)| := by
        have : (1 : ℤ) ≤ |n - n0| := Int.one_le_abs (sub_ne_zero.2 hne')
        exact_mod_cast this
      rcases abs_cases ((n : ℝ) - n0) with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith
    rw [hn, hnn]
  have hsmooth : ∀ x₀ ∈ U, ContDiffAt ℝ ∞ α x₀ := by
    intro x₀ hx₀
    obtain ⟨a, ha, ⟨k, hk⟩, -⟩ := hlocα x₀ hx₀
    exact (ha.add contDiffAt_const).congr_of_eventuallyEq hk
  refine ⟨α, fun x hx => (hsmooth x hx).contDiffWithinAt, hvalid, ?_⟩
  intro x₀ hx₀ ξ
  obtain ⟨a, ha, ⟨k, hk⟩, hd⟩ := hlocα x₀ hx₀
  rw [hd ξ]
  have : fderiv ℝ α x₀ = fderiv ℝ a x₀ := by
    rw [hk.fderiv_eq]
    exact fderiv_add_const k
  rw [this]

/-- `θ` under a lifted deck transformation: `(lift g)^*θ = w(g) θ`, pointwise. -/
theorem bsa_theta_lift (g : Pihat) (q : I.D.P) (w : E7) :
    I.D.θ.val (I.D.lift g q) ![mfderiv 𝓘₇ 𝓘₇ (I.D.lift g) q w] = ((wPihat g : ℤ) : ℝ) * I.D.θ.val q ![w] := by
  have h := congrArg (fun φ : TauCeti.SmoothForm 𝓘₇ I.D.P ℝ 1 => φ.val q ![w]) (I.D.lift_θ g)
  have h2 : (TauCeti.SmoothForm.mpullback (I.D.lift g) (I.D.lift_smooth g) I.D.θ).val q ![w] =
      I.D.θ.val (I.D.lift g q) ![mfderiv 𝓘₇ 𝓘₇ (I.D.lift g) q w] :=
    TauCeti.SmoothForm.mpullback_apply_one (I.D.lift g) (I.D.lift_smooth g) I.D.θ q w
  rw [← h2]
  refine h.trans ?_
  show (((wPihat g : ℤ) : ℝ) • I.D.θ.val q) ![w] = _
  simp [ContinuousAlternatingMap.smul_apply]

theorem bsa_theta_deck (g : Pihat) (B' : E → BulkCover I.D) (x ξ : E)
    (hB' : MDifferentiableAt 𝓘(ℝ, E) 𝓘₇ B' x) :
    atPoint (thetaCover I.D).val (g • B' x) ![(mfderiv 𝓘(ℝ, E) 𝓘₇ (fun y => g • B' y) x ξ : E7)] =
      ((wPihat g : ℤ) : ℝ) * atPoint (thetaCover I.D).val (B' x) ![(mfderiv 𝓘(ℝ, E) 𝓘₇ B' x ξ : E7)] := by
  rw [bsa_theta_read I (fun y => g • B' y) x ξ, bsa_theta_read I B' x ξ]
  have hv : MDifferentiableAt 𝓘(ℝ, E) 𝓘₇ (fun y => (B' y).1) x :=
    (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff (U := bulkCoverOpens I.D)).2 hB'
  have hcomp : (fun y => (g • B' y).1) = (I.D.lift g) ∘ (fun y => (B' y).1) := rfl
  have hc := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘₇) (I'' := 𝓘₇) x
    ((I.D.lift_smooth g _).mdifferentiableAt (by simp)) hv
  have hc2 := congrArg (fun L => L ξ) hc
  rw [hcomp]
  erw [hc2]
  exact bsa_theta_lift I g _ _

theorem bsa_angle_deck {U : Set E} (hUo : IsOpen U) (hUc : Convex ℝ U) (g : Pihat) {A B' : E → BulkCover I.D}
    (hA : ContMDiffOn 𝓘(ℝ, E) 𝓘₇ ∞ A U) (hB' : ContMDiffOn 𝓘(ℝ, E) 𝓘₇ ∞ B' U)
    (hπ : ∀ x ∈ U, bulkProj I.D (A x) = bulkProj I.D (g • B' x)) :
    ∃ α : E → ℝ, ContDiffOn ℝ ∞ α U ∧ (∀ x ∈ U, g • B' x = rotB I (α x) (A x)) ∧
      ∀ x ∈ U, ∀ ξ : E,
        ((wPihat g : ℤ) : ℝ) * atPoint (thetaCover I.D).val (B' x) ![(mfderiv 𝓘(ℝ, E) 𝓘₇ B' x ξ : E7)] -
          atPoint (thetaCover I.D).val (A x) ![(mfderiv 𝓘(ℝ, E) 𝓘₇ A x ξ : E7)] =
            I.P.gs * fderiv ℝ α x ξ := by
  have hg : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun p : BulkCover I.D => g • p) :=
    (bulk_contMDiffConstSMul I.D).contMDiff_const_smul g
  have hB : ContMDiffOn 𝓘(ℝ, E) 𝓘₇ ∞ (fun y => g • B' y) U := hg.comp_contMDiffOn hB'
  obtain ⟨α, hα, hv, hd⟩ := bsa_angle I hUo hUc hA hB hπ
  refine ⟨α, hα, hv, fun x hx ξ => ?_⟩
  rw [← bsa_theta_deck I g B' x ξ ((hB' x hx).contMDiffAt (hUo.mem_nhds hx) |>.mdifferentiableAt (by simp))]
  exact hd x hx ξ

end

end Approx
end EinsteinSmallDiameter
