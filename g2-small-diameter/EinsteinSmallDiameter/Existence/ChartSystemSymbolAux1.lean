import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2
import EinsteinSmallDiameter.Existence.DTFactor
import EinsteinSmallDiameter.G2.HodgeIdentities

/-!
# Aux 1 for `ChartSystemSymbol.lean`: frame independence and smoothness of the transported operators

For a continuous linear map `L : Λᵏ → Λˡ` commuting with the stabiliser of `φ₀` (a subgroup of
`SO(7)`), the conjugate `a ↦ (a^*) ∘ L ∘ ((a⁻¹)^*)` is independent of the frame, hence a smooth function of
the positive form (`csym_contDiffOn_frameConj`); the same for scalar bilinear expressions
(`csym_contDiffOn_bf`, `csym_contDiffOn_inner2`, `csym_contDiffOn_inner3`).
-/

open scoped RealInnerProductSpace ContDiff Topology
namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

theorem csym_stab_isom (C : E7 ≃L[ℝ] E7) (hC : pullAlt (C : E7 →L[ℝ] E7) phi0 = phi0) :
    ∃ D : E7 ≃ₗᵢ[ℝ] E7, (D : E7 →ₗ[ℝ] E7) = (C : E7 →ₗ[ℝ] E7) := by
  exact ⟨{ C.toLinearEquiv with norm_map' := norm_apply_of_pullAlt_phi0 C hC }, rfl⟩

theorem csym_stab_star (C : E7 ≃L[ℝ] E7) (hC : pullAlt (C : E7 →L[ℝ] E7) phi0 = phi0)
    {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (β : Alt k) :
    pullAlt (C : E7 →L[ℝ] E7) (o7.formHodgeStar hkl β) =
      o7.formHodgeStar hkl (pullAlt (C : E7 →L[ℝ] E7) β) := by
  obtain ⟨D, hD⟩ := csym_stab_isom C hC
  have hdet : 0 < LinearMap.det (D.toLinearEquiv : E7 →ₗ[ℝ] E7) := by
    have : (D.toLinearEquiv : E7 →ₗ[ℝ] E7) = (C : E7 →ₗ[ℝ] E7) := hD
    rw [this, det_eq_one C (gram_det C hC)]; exact one_pos
  have hor : Orientation.map (Fin 7) D.toLinearEquiv o7 = o7 :=
    (Orientation.map_eq_iff_det_pos o7 D.toLinearEquiv (by rw [G2.finrank_E7.out]; simp)).2 hdet
  have h := Orientation.formHodgeStar_compContinuousLinearMap (o := o7) D hkl hkl β
  rw [hor] at h
  have hDC : D.toLinearIsometry.toContinuousLinearMap = (C : E7 →L[ℝ] E7) := by
    exact ContinuousLinearMap.ext fun v => congrArg (fun f : E7 →ₗ[ℝ] E7 => f v) hD
  rw [hDC] at h
  exact h

noncomputable def csymCompCLM {k : ℕ} (a : E7 →L[ℝ] E7) : Alt k →L[ℝ] Alt k :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM a

theorem csymCompCLM_apply {k : ℕ} (a : E7 →L[ℝ] E7) (x : Alt k) :
    csymCompCLM a x = pullAlt a x := rfl

theorem csym_contDiff_compCLM (k : ℕ) :
    ContDiff ℝ ∞ (fun a : E7 →L[ℝ] E7 => (csymCompCLM a : Alt k →L[ℝ] Alt k)) := by
  rw [contDiff_clm_apply_iff]
  intro x
  exact contDiff_pullAlt x

/-- conjugation of an operator by the pullback of `a` -/
noncomputable def csymConj {k l : ℕ} (L : Alt k →L[ℝ] Alt l) (a : E7 →L[ℝ] E7) :
    Alt k →L[ℝ] Alt l :=
  (csymCompCLM a : Alt l →L[ℝ] Alt l).comp (L.comp (csymCompCLM (Ring.inverse a)))

theorem csymConj_apply {k l : ℕ} (L : Alt k →L[ℝ] Alt l) (A : E7 ≃L[ℝ] E7) (β : Alt k) :
    csymConj L (A : E7 →L[ℝ] E7) β =
      pullAlt (A : E7 →L[ℝ] E7) (L (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) β)) := by
  have : Ring.inverse (A : E7 →L[ℝ] E7) = (A.symm : E7 →L[ℝ] E7) := by
    rw [ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]
  simp [csymConj, this, csymCompCLM_apply]

theorem csym_contDiffAt_conj {k l : ℕ} (L : Alt k →L[ℝ] Alt l) (A : E7 ≃L[ℝ] E7) :
    ContDiffAt ℝ ∞ (csymConj L) (A : E7 →L[ℝ] E7) := by
  have h1 : ContDiffAt ℝ ∞ (fun a : E7 →L[ℝ] E7 => Ring.inverse a) (A : E7 →L[ℝ] E7) := by
    have := contDiffAt_ringInverse (n := ∞) ℝ (ContinuousLinearEquiv.toUnit A)
    exact this
  have h2 : ContDiffAt ℝ ∞ (fun a : E7 →L[ℝ] E7 => (csymCompCLM (Ring.inverse a) : Alt k →L[ℝ] Alt k))
      (A : E7 →L[ℝ] E7) :=
    ((csym_contDiff_compCLM k).contDiffAt).comp _ h1
  have h3 : ContDiffAt ℝ ∞ (fun a : E7 →L[ℝ] E7 => (csymCompCLM a : Alt l →L[ℝ] Alt l))
      (A : E7 →L[ℝ] E7) := (csym_contDiff_compCLM l).contDiffAt
  exact h3.clm_comp (contDiffAt_const.clm_comp h2)


theorem csym_conj_indep {k l : ℕ} (L : Alt k →L[ℝ] Alt l)
    (hL : ∀ C : E7 ≃L[ℝ] E7, pullAlt (C : E7 →L[ℝ] E7) phi0 = phi0 →
      ∀ x, pullAlt (C : E7 →L[ℝ] E7) (L x) = L (pullAlt (C : E7 →L[ℝ] E7) x))
    {A B : E7 ≃L[ℝ] E7} (h : pullAlt (A : E7 →L[ℝ] E7) stdPhi = pullAlt (B : E7 →L[ℝ] E7) stdPhi) :
    csymConj L (A : E7 →L[ℝ] E7) = csymConj L (B : E7 →L[ℝ] E7) := by
  rw [stdPhi_eq_phi0] at h
  have hC := pullAlt_phi0_trans_symm h
  set C := A.symm.trans B with hCdef
  have hBA : (B : E7 →L[ℝ] E7) = (C : E7 →L[ℝ] E7).comp (A : E7 →L[ℝ] E7) := by
    ext v; simp [hCdef]
  have hBs : ((B.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp ((C.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
    ext v; simp [hCdef]
  ext β : 1
  rw [csymConj_apply, csymConj_apply, hBs, hBA, pullAlt_comp, pullAlt_comp, hL C hC,
    pullAlt_pullAlt_symm]

theorem csym_smooth_of_frame {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Ψ : Alt 3 → X) (G : (E7 →L[ℝ] E7) → X)
    (hG : ∀ A : E7 ≃L[ℝ] E7, ContDiffAt ℝ ∞ G (A : E7 →L[ℝ] E7))
    (hΨ : ∀ A : E7 ≃L[ℝ] E7, Ψ (pullAlt (A : E7 →L[ℝ] E7) stdPhi) = G (A : E7 →L[ℝ] E7)) :
    ContDiffOn ℝ ∞ Ψ {w : Alt 3 | IsPositive w} := by
  refine contDiffOn_of_locally_contDiffOn (fun w₀ h₀ => ?_)
  obtain ⟨U, hU, F, hF, hFw⟩ := exists_local_frame h₀
  obtain ⟨V, hVU, hVo, hw₀V⟩ := _root_.mem_nhds_iff.mp hU
  refine ⟨V, hVo, hw₀V, ?_⟩
  have hsm : ContDiffOn ℝ ∞ (fun w => G (F w)) V := by
    intro w hw
    obtain ⟨A, hA, hwA⟩ := hFw w (hVU hw)
    have hGA : ContDiffAt ℝ ∞ G (F w) := by rw [← hA]; exact hG A
    exact hGA.comp_contDiffWithinAt w ((hF.mono hVU) w hw)
  refine (hsm.mono Set.inter_subset_right).congr (fun w hw => ?_)
  obtain ⟨A, hA, hwA⟩ := hFw w (hVU hw.2)
  rw [← hA, hwA]
  exact hΨ A

theorem csym_contDiffOn_frameConj {k l : ℕ} (L : Alt k →L[ℝ] Alt l)
    (hL : ∀ C : E7 ≃L[ℝ] E7, pullAlt (C : E7 →L[ℝ] E7) phi0 = phi0 →
      ∀ x, pullAlt (C : E7 →L[ℝ] E7) (L x) = L (pullAlt (C : E7 →L[ℝ] E7) x)) :
    ContDiffOn ℝ ∞ (fun w : Alt 3 => csymConj L (frame w : E7 →L[ℝ] E7)) {w : Alt 3 | IsPositive w} := by
  refine csym_smooth_of_frame _ (csymConj L) (csym_contDiffAt_conj L) (fun A => ?_)
  have hpos : IsPositive (pullAlt (A : E7 →L[ℝ] E7) stdPhi) := ⟨A, rfl⟩
  exact csym_conj_indep L hL (frame_spec hpos).symm

/-- the star of the standard structure as a CLM -/
noncomputable def csymStar0 {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) : Alt k →L[ℝ] Alt l :=
  LinearMap.toContinuousLinearMap (o7.formHodgeStar hkl : Alt k →ₗ[ℝ] Alt l)

theorem csymStar0_apply {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (β : Alt k) :
    csymStar0 hkl β = o7.formHodgeStar hkl β := rfl

noncomputable def csymT0 : Alt 3 →L[ℝ] Alt 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := opT
      map_add' := fun x y => by
        simp only [opT, pi1_add]; ext v; simp; ring
      map_smul' := fun c x => by
        simp only [opT, pi1_smul]; ext v; simp; ring }

theorem csymT0_apply (η : Alt 3) : csymT0 η = opT η := rfl

theorem csym_stab_isom' (C : E7 ≃L[ℝ] E7) (hC : pullAlt (C : E7 →L[ℝ] E7) phi0 = phi0) :
    ∀ v, ‖C v‖ = ‖v‖ := norm_apply_of_pullAlt_phi0 C hC

theorem csym_stab_T (C : E7 ≃L[ℝ] E7) (hC : pullAlt (C : E7 →L[ℝ] E7) phi0 = phi0) (x : Alt 3) :
    pullAlt (C : E7 →L[ℝ] E7) (csymT0 x) = csymT0 (pullAlt (C : E7 →L[ℝ] E7) x) := by
  simp only [csymT0_apply, opT]
  have := pi1_pullAlt C (norm_apply_of_pullAlt_phi0 C hC) hC x
  rw [this]
  ext v; simp [pullAlt]

theorem csym_contDiffOn_star {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) :
    ContDiffOn ℝ ∞ (fun w : Alt 3 => csymConj (csymStar0 hkl) (frame w : E7 →L[ℝ] E7))
      {w : Alt 3 | IsPositive w} :=
  csym_contDiffOn_frameConj _ (fun C hC x => csym_stab_star C hC hkl x)

theorem csym_contDiffOn_T :
    ContDiffOn ℝ ∞ (fun w : Alt 3 => csymConj csymT0 (frame w : E7 →L[ℝ] E7))
      {w : Alt 3 | IsPositive w} :=
  csym_contDiffOn_frameConj _ (fun C hC x => csym_stab_T C hC x)

/-! bilinear forms -/

/-- standard inner product of 2-forms as a bilinear CLM -/
theorem csym_altInner2_eq_formInner (η ζ : Alt 2) :
    altInner2 η ζ = TauCeti.alternatingFormInner E7 2 η ζ := by
  rw [inner_expand, sum_pi_two]
  unfold altInner2
  simp only [ecoef, Nat.factorial]
  norm_num
  have hf : ∀ i j : Fin 7, (fun i_1 => e (![i, j] i_1)) = ![e i, e j] := by
    intro i j; funext x; fin_cases x <;> rfl
  simp only [hf]

theorem csym_altInner2_pullAlt_of_isometry (A : E7 ≃L[ℝ] E7) (hA : ∀ v, ‖A v‖ = ‖v‖)
    (η ζ : Alt 2) :
    altInner2 (pullAlt (A : E7 →L[ℝ] E7) η) (pullAlt (A : E7 →L[ℝ] E7) ζ) = altInner2 η ζ := by
  rw [csym_altInner2_eq_formInner, csym_altInner2_eq_formInner]
  let L : E7 ≃ₗᵢ[ℝ] E7 := { A.toLinearEquiv with norm_map' := hA }
  rw [TauCeti.alternatingFormInner_eq_sum eb, TauCeti.alternatingFormInner_eq_sum (eb.map L)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : (eb.map L : Fin 7 → E7) ∘ Set.powersetCard.ofFinEmbEquiv.symm s =
    (A : E7 →L[ℝ] E7) ∘ (eb ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
    funext i; simp [L]
  rw [this]
  rfl

theorem csym_bf_indep {k : ℕ} (bf : Alt k → Alt k → ℝ)
    (hbf : ∀ C : E7 ≃L[ℝ] E7, pullAlt (C : E7 →L[ℝ] E7) phi0 = phi0 →
      ∀ x y, bf (pullAlt (C : E7 →L[ℝ] E7) x) (pullAlt (C : E7 →L[ℝ] E7) y) = bf x y)
    {A B : E7 ≃L[ℝ] E7}
    (h : pullAlt (A : E7 →L[ℝ] E7) stdPhi = pullAlt (B : E7 →L[ℝ] E7) stdPhi) (x y : Alt k) :
    bf (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x) (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) y) =
      bf (pullAlt ((B.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x)
        (pullAlt ((B.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) y) := by
  rw [stdPhi_eq_phi0] at h
  have hC := pullAlt_phi0_trans_symm h
  set C := A.symm.trans B with hCdef
  have hBs : ((B.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp ((C.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
    ext v; simp [hCdef]
  rw [hBs, pullAlt_comp, pullAlt_comp]
  have := hbf C hC (pullAlt (((C.symm : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7)
      (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x))
    (pullAlt (((C.symm : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7) (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) y))
  rw [pullAlt_pullAlt_symm, pullAlt_pullAlt_symm] at this
  exact this

theorem csym_contDiffAt_ringInv (A : E7 ≃L[ℝ] E7) :
    ContDiffAt ℝ ∞ (fun a : E7 →L[ℝ] E7 => Ring.inverse a) (A : E7 →L[ℝ] E7) := by
  have := contDiffAt_ringInverse (n := ∞) ℝ (ContinuousLinearEquiv.toUnit A)
  exact this

theorem csym_contDiffAt_pullInv {k : ℕ} (A : E7 ≃L[ℝ] E7) (x₀ : Alt k) :
    ContDiffAt ℝ ∞ (fun p : (E7 →L[ℝ] E7) × Alt k => csymCompCLM (Ring.inverse p.1) p.2)
      ((A : E7 →L[ℝ] E7), x₀) := by
  have h2 : ContDiffAt ℝ ∞ (fun a : E7 →L[ℝ] E7 => (csymCompCLM (Ring.inverse a) : Alt k →L[ℝ] Alt k))
      (A : E7 →L[ℝ] E7) :=
    ((csym_contDiff_compCLM k).contDiffAt).comp _ (csym_contDiffAt_ringInv A)
  have h3 : ContDiffAt ℝ ∞ (fun p : (E7 →L[ℝ] E7) × Alt k =>
      (csymCompCLM (Ring.inverse p.1) : Alt k →L[ℝ] Alt k)) ((A : E7 →L[ℝ] E7), x₀) :=
    ContDiffAt.comp (g := fun a : E7 →L[ℝ] E7 => (csymCompCLM (Ring.inverse a) : Alt k →L[ℝ] Alt k))
      (f := Prod.fst) ((A : E7 →L[ℝ] E7), x₀) h2 contDiffAt_fst
  exact h3.clm_apply contDiffAt_snd

/-- local smoothness of frame-conjugated scalar bilinear expressions -/
theorem csym_contDiffOn_bf {k : ℕ} (bf : Alt k → Alt k → ℝ)
    (hbf : ∀ C : E7 ≃L[ℝ] E7, pullAlt (C : E7 →L[ℝ] E7) phi0 = phi0 →
      ∀ x y, bf (pullAlt (C : E7 →L[ℝ] E7) x) (pullAlt (C : E7 →L[ℝ] E7) y) = bf x y)
    (hsm : ContDiff ℝ ∞ (fun p : Alt k × Alt k => bf p.1 p.2))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P} {w' : P → Alt 3}
    {α β : P → Alt k} (hw : ContDiffOn ℝ ∞ w' s) (hpos : ∀ p ∈ s, IsPositive (w' p))
    (hα : ContDiffOn ℝ ∞ α s) (hβ : ContDiffOn ℝ ∞ β s) :
    ContDiffOn ℝ ∞ (fun p => bf (pullAlt ((frame (w' p)).symm : E7 →L[ℝ] E7) (α p))
      (pullAlt ((frame (w' p)).symm : E7 →L[ℝ] E7) (β p))) s := by
  intro p₀ hp₀
  obtain ⟨U, hU, F, hF, hFw⟩ := exists_local_frame (hpos p₀ hp₀)
  have hmem : w' ⁻¹' U ∈ 𝓝[s] p₀ :=
    (hw.continuousOn.continuousWithinAt hp₀).preimage_mem_nhdsWithin hU
  rw [← contDiffWithinAt_inter' hmem]
  have hF' : ContDiffWithinAt ℝ ∞ (fun p => F (w' p)) (s ∩ w' ⁻¹' U) p₀ := by
    refine ContDiffWithinAt.comp p₀ ?_ ((hw p₀ hp₀).mono Set.inter_subset_left)
      (fun p hp => hp.2)
    exact hF _ (mem_of_mem_nhds hU)
  obtain ⟨A₀, hA₀, hwA₀⟩ := hFw (w' p₀) (mem_of_mem_nhds hU)
  have hα' : ContDiffWithinAt ℝ ∞ α (s ∩ w' ⁻¹' U) p₀ := (hα p₀ hp₀).mono Set.inter_subset_left
  have hβ' : ContDiffWithinAt ℝ ∞ β (s ∩ w' ⁻¹' U) p₀ := (hβ p₀ hp₀).mono Set.inter_subset_left
  have hxa : ContDiffWithinAt ℝ ∞ (fun p => csymCompCLM (Ring.inverse (F (w' p))) (α p))
      (s ∩ w' ⁻¹' U) p₀ := by
    have hAt := csym_contDiffAt_pullInv (k := k) A₀ (α p₀)
    rw [hA₀] at hAt
    exact hAt.comp_contDiffWithinAt p₀ (hF'.prodMk hα')
  have hxb : ContDiffWithinAt ℝ ∞ (fun p => csymCompCLM (Ring.inverse (F (w' p))) (β p))
      (s ∩ w' ⁻¹' U) p₀ := by
    have hAt := csym_contDiffAt_pullInv (k := k) A₀ (β p₀)
    rw [hA₀] at hAt
    exact hAt.comp_contDiffWithinAt p₀ (hF'.prodMk hβ')
  have hmain : ContDiffWithinAt ℝ ∞ (fun p => bf (csymCompCLM (Ring.inverse (F (w' p))) (α p))
      (csymCompCLM (Ring.inverse (F (w' p))) (β p))) (s ∩ w' ⁻¹' U) p₀ :=
    hsm.contDiffAt.comp_contDiffWithinAt p₀ (hxa.prodMk hxb)
  refine hmain.congr (fun p hp => ?_) ?_
  · obtain ⟨A, hA, hwA⟩ := hFw (w' p) hp.2
    have hpA : IsPositive (w' p) := hpos p hp.1
    have hind := csym_bf_indep bf hbf (A := A) (B := frame (w' p))
      (by rw [← hwA]; exact frame_spec hpA)
      (α p) (β p)
    have hinv : Ring.inverse (F (w' p)) = ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
      rw [← hA, ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]
    simp only [csymCompCLM_apply, hinv]
    exact hind.symm
  · obtain ⟨A, hA, hwA⟩ := hFw (w' p₀) (mem_of_mem_nhds hU)
    have hpA : IsPositive (w' p₀) := hpos p₀ hp₀
    have hind := csym_bf_indep bf hbf (A := A) (B := frame (w' p₀))
      (by rw [← hwA]; exact frame_spec hpA)
      (α p₀) (β p₀)
    have hinv : Ring.inverse (F (w' p₀)) = ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
      rw [← hA, ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]
    simp only [csymCompCLM_apply, hinv]
    exact hind.symm

noncomputable def csymEval {k : ℕ} (t : Fin k → E7) : Alt k →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => u t, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem csymEval_apply {k : ℕ} (t : Fin k → E7) (u : Alt k) : csymEval t u = u t := rfl

theorem csym_contDiff_altInner2 : ContDiff ℝ ∞ (fun p : Alt 2 × Alt 2 => altInner2 p.1 p.2) := by
  unfold altInner2
  refine contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_)
  have h1 : ContDiff ℝ ∞ (fun p : Alt 2 × Alt 2 => csymEval ![E7.e i, E7.e j] p.1) :=
    (csymEval _).contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : Alt 2 × Alt 2 => csymEval ![E7.e i, E7.e j] p.2) :=
    (csymEval _).contDiff.comp contDiff_snd
  exact h1.mul h2

theorem csym_contDiff_altInner3 : ContDiff ℝ ∞ (fun p : Alt 3 × Alt 3 => altInner3 p.1 p.2) := by
  unfold altInner3
  refine contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.sum fun k _ => ?_)
  have h1 : ContDiff ℝ ∞ (fun p : Alt 3 × Alt 3 => csymEval ![E7.e i, E7.e j, E7.e k] p.1) :=
    (csymEval _).contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : Alt 3 × Alt 3 => csymEval ![E7.e i, E7.e j, E7.e k] p.2) :=
    (csymEval _).contDiff.comp contDiff_snd
  exact h1.mul h2

theorem csym_contDiffOn_inner2 {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {w' : P → Alt 3} {α β : P → Alt 2} (hw : ContDiffOn ℝ ∞ w' s)
    (hpos : ∀ p ∈ s, IsPositive (w' p)) (hα : ContDiffOn ℝ ∞ α s) (hβ : ContDiffOn ℝ ∞ β s) :
    ContDiffOn ℝ ∞ (fun p => inner2φ (w' p) (α p) (β p)) s :=
  csym_contDiffOn_bf altInner2 (fun C hC x y => csym_altInner2_pullAlt_of_isometry C
    (norm_apply_of_pullAlt_phi0 C hC) x y) csym_contDiff_altInner2 hw hpos hα hβ

theorem csym_contDiffOn_inner3 {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {w' : P → Alt 3} {α β : P → Alt 3} (hw : ContDiffOn ℝ ∞ w' s)
    (hpos : ∀ p ∈ s, IsPositive (w' p)) (hα : ContDiffOn ℝ ∞ α s) (hβ : ContDiffOn ℝ ∞ β s) :
    ContDiffOn ℝ ∞ (fun p => inner3φ (w' p) (α p) (β p)) s :=
  csym_contDiffOn_bf altInner3 (fun C hC x y => altInner3_pullAlt_of_isometry C
    (norm_apply_of_pullAlt_phi0 C hC) x y) csym_contDiff_altInner3 hw hpos hα hβ

end Existence
end EinsteinSmallDiameter
