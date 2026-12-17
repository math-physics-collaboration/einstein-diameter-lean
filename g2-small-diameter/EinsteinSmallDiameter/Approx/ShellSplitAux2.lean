import EinsteinSmallDiameter.Approx.ShellParts
import EinsteinSmallDiameter.Approx.CoreCorrectionParts
import EinsteinSmallDiameter.Approx.ShellSplitAux
import EinsteinSmallDiameter.Approx.VerifyAuxK3
import EinsteinSmallDiameter.Approx.BulkTorsion

/-!
# Helpers of `ShellSplit.exists_phiAddCore`

Local lifts of `ν_F` through the covering `BulkCover → Bulk` (`lift_exists`), independence of the pull-back of a
`Π̂`-invariant form from the choice of lift (`goodLift_germ`, `liftVal`), `Π̂`-invariance and smoothness of `φ_add`
(`phiAdd_pihat_inv`, `phiAdd_smooth`; the latter uses the lemma `BulkTorsion.bt_hF_smooth`), and the cut-off `cutPsi`.
-/

open scoped ContDiff Manifold ENNReal NNReal
namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil AHEndModel

/-- `Φ_F` conjugates `Π̂` into itself. -/
theorem aux2_phiConj_mem (F : Fam) {g : Equiv.Perm H} (hg : g ∈ Pihat) : Phi F * g * (Phi F)⁻¹ ∈ Pihat := by
  cases F with
  | F0 => simpa [Phi] using hg
  | F3 => exact ((Phi3_normalises).2.2 g hg).1
  | F1 => exact ((Phi1_normalises).2.2 g hg).1
  | F2 => exact ((Phi2_normalises).2.2 g hg).1

/-- `c_F` is `Π̂`-invariant (`hF_invariant`, needs `L₂ = L₃`). -/
theorem aux2_cF_invariant (P : Params) (h23 : P.L2 = P.L3) (F : Fam) {g : Equiv.Perm H} (hg : g ∈ Pihat) (y : H) :
    cF P F (g y) = cF P F y := by
  unfold cF
  rw [Finset.sum_congr rfl fun F' _ ↦ hF_invariant P h23 F' hg y]

theorem aux2_cutoff_contDiff : ContDiff ℝ ∞ cutoff := by
  unfold cutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

section Lifts
variable (I : ConstructionInput) (F : Fam)

/-- A smooth local lift of `ν_F` through `q`. -/
def GoodLift (q : CoreCover I.P I.AH) (ℓ : CoreCover I.P I.AH → BulkCover I.D) : Prop :=
  ∃ U : Set (CoreCover I.P I.AH), IsOpen U ∧ q ∈ U ∧ U ⊆ {q' | I.P.R < I.P.gs * I.AH.r q'.1.2} ∧
    ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ∀ q' ∈ U, I.N.ν F q' = Quotient.mk _ (ℓ q')

theorem lift_exists (q : CoreCover I.P I.AH) (hq : I.P.R < I.P.gs * I.AH.r q.1.2) (p : BulkCover I.D)
    (hp : I.N.ν F q = Quotient.mk _ p) :
    ∃ ℓ, GoodLift I F q ℓ ∧ ℓ q = p := by
  have hloc := I.N.ν_localDiffeo F
  have hmk : IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞
      (Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D))) :=
    TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E7)) (n := ∞) (G := Pihat) (M := BulkCover I.D)
  have hp' := hmk p
  set σ := hp'.localInverse with hσ
  have hν : ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (I.N.ν F) {q' | I.P.R < I.P.gs * I.AH.r q'.1.2} := hloc.contMDiffOn
  have hopen : IsOpen {q' : CoreCover I.P I.AH | I.P.R < I.P.gs * I.AH.r q'.1.2} :=
    isOpen_lt continuous_const (continuous_const.mul
      (I.AH.r_continuous.comp (continuous_snd.comp continuous_subtypeVal)))
  have hmem : I.N.ν F q ∈ σ.source := by
    rw [hp]; exact hp'.localInverse_mem_source
  refine ⟨fun q' ↦ σ (I.N.ν F q'),
    ⟨{q' | I.P.R < I.P.gs * I.AH.r q'.1.2} ∩ (I.N.ν F) ⁻¹' σ.source,
      hν.continuousOn.isOpen_inter_preimage hopen σ.open_source, ⟨hq, hmem⟩, Set.inter_subset_left,
      (hp'.contMDiffOn_localInverse).comp (hν.mono Set.inter_subset_left) (fun q' hq' ↦ hq'.2),
      fun q' hq' ↦ (hp'.localInverse_right_inv hq'.2).symm⟩, ?_⟩
  show σ (I.N.ν F q) = p
  rw [hp]
  exact hp'.localInverse_left_inv hp'.localInverse_mem_target

theorem goodLift_germ {φ : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3}
    (hφ : ∀ g : Pihat, TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p : BulkCover I.D => g • p) φ = φ)
    {q : CoreCover I.P I.AH} {ℓ₁ ℓ₂ : CoreCover I.P I.AH → BulkCover I.D}
    (h₁ : GoodLift I F q ℓ₁) (h₂ : GoodLift I F q ℓ₂) :
    TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ₁ φ q = TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ₂ φ q := by
  obtain ⟨U₁, hU₁, hq₁, -, hl₁, hν₁⟩ := h₁
  obtain ⟨U₂, hU₂, hq₂, -, hl₂, hν₂⟩ := h₂
  have hmk : IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞
      (Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D))) :=
    TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E7)) (n := ∞) (G := Pihat) (M := BulkCover I.D)
  have heq : Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D)) (ℓ₁ q) =
      Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D)) (ℓ₂ q) := by
    rw [← hν₁ q hq₁, ← hν₂ q hq₂]
  obtain ⟨g, hg⟩ : ∃ g : Pihat, g • ℓ₂ q = ℓ₁ q := by
    have := Quotient.exact heq
    exact MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 this)
  have hgm : MDifferentiable 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p : BulkCover I.D => g • p) := ksmul_mdiff I.D g
  obtain ⟨Φ, hΦs, hΦeq⟩ := hmk (ℓ₁ q)
  have hc₁ : ContinuousAt ℓ₁ q := hl₁.continuousOn.continuousAt (hU₁.mem_nhds hq₁)
  have hc₂ : ContinuousAt ℓ₂ q := hl₂.continuousOn.continuousAt (hU₂.mem_nhds hq₂)
  have hc₃ : ContinuousAt (fun q' ↦ g • ℓ₂ q') q := (continuous_const_smul g).continuousAt.comp hc₂
  have hev : ℓ₁ =ᶠ[nhds q] fun q' ↦ g • ℓ₂ q' := by
    have e1 : ∀ᶠ q' in nhds q, ℓ₁ q' ∈ Φ.source := hc₁.eventually (Φ.open_source.mem_nhds hΦs)
    have e2 : ∀ᶠ q' in nhds q, g • ℓ₂ q' ∈ Φ.source :=
      hc₃.eventually (Φ.open_source.mem_nhds (by show g • ℓ₂ q ∈ _; rw [hg]; exact hΦs))
    filter_upwards [e1, e2, hU₁.mem_nhds hq₁, hU₂.mem_nhds hq₂] with q' a b c d
    refine Φ.injOn a b ?_
    rw [← hΦeq a, ← hΦeq b, ← hν₁ q' c]
    show _ = Quotient.mk _ (g • ℓ₂ q')
    rw [Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g, rfl⟩)), hν₂ q' d]
  have hd₁ : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ₂ q :=
    (hl₂.contMDiffAt (hU₂.mem_nhds hq₂)).mdifferentiableAt (by simp)
  rw [hev.mpullback_eq, show (fun q' ↦ g • ℓ₂ q') = (fun p : BulkCover I.D => g • p) ∘ ℓ₂ from rfl,
    TauCeti.mpullback_comp_at hd₁ (hgm _), hφ g]

/-- A chosen local lift of `ν_F` at a point where `ν_F` is defined. -/
noncomputable def liftOf (q : CoreCover I.P I.AH) (h : I.P.R < I.P.gs * I.AH.r q.1.2) :
    CoreCover I.P I.AH → BulkCover I.D :=
  Classical.choose (lift_exists I F q h (Classical.choose (Quotient.exists_rep (I.N.ν F q)))
    (Classical.choose_spec (Quotient.exists_rep (I.N.ν F q))).symm)

theorem liftOf_good (q : CoreCover I.P I.AH) (h : I.P.R < I.P.gs * I.AH.r q.1.2) :
    GoodLift I F q (liftOf I F q h) :=
  (Classical.choose_spec (lift_exists I F q h (Classical.choose (Quotient.exists_rep (I.N.ν F q)))
    (Classical.choose_spec (Quotient.exists_rep (I.N.ν F q))).symm)).1

/-- The value at `q` of `ν_F^*φ` (through any local lift), `0` where `ν_F` is not defined. -/
noncomputable def liftVal (φ : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3) (q : CoreCover I.P I.AH) : Alt 3 :=
  if h : I.P.R < I.P.gs * I.AH.r q.1.2 then
    (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (liftOf I F q h) φ q : Alt 3)
  else 0

theorem liftVal_eq {φ : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3}
    (hφ : ∀ g : Pihat, TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p : BulkCover I.D => g • p) φ = φ)
    {q : CoreCover I.P I.AH} {ℓ : CoreCover I.P I.AH → BulkCover I.D} (h : GoodLift I F q ℓ) :
    liftVal I F φ q = TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ φ q := by
  obtain ⟨U, hU, hqU, hsub, hl, hν⟩ := h
  have hq' : I.P.R < I.P.gs * I.AH.r q.1.2 := hsub hqU
  unfold liftVal
  refine (dif_pos hq').trans ?_
  exact goodLift_germ I F hφ (liftOf_good I F q hq') ⟨U, hU, hqU, hsub, hl, hν⟩
end Lifts

theorem phiAdd_eq_rough (I : ConstructionInput) :
    phiAdd I = -(kTh I.D 0 5) - kTh I.D 1 3 + kTh I.D 2 4 +
      (fun p ↦ cF I.P Fam.F0 (bulkProj I.D p) • kE I.D 0 1 2 p) +
      (fun p ↦ cF I.P Fam.F3 (bulkProj I.D p) • kE I.D 0 3 4 p) +
      (fun p ↦ cF I.P Fam.F1 (bulkProj I.D p) • kE I.D 2 3 5 p) +
      (fun p ↦ cF I.P Fam.F2 (bulkProj I.D p) • kE I.D 1 4 5 p) := by
  funext p
  simp only [phiAdd, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, kTh, kE, e3, w12, w11, eC, atPoint]
  have key : ∀ (t : Alt 1) (a b c : Alt 2),
      ContinuousAlternatingMap.wedge t (-a - b + c) = -(ContinuousAlternatingMap.wedge t a) -
        ContinuousAlternatingMap.wedge t b + ContinuousAlternatingMap.wedge t c := by
    intro t a b c
    let f : Alt 2 →+ Alt 3 := AddMonoidHom.mk' (fun x ↦ ContinuousAlternatingMap.wedge t x)
      (ContinuousAlternatingMap.wedge_add_right t)
    have : f (-a - b + c) = -f a - f b + f c := by rw [map_add, map_sub, map_neg]
    exact this
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (key _ _ _ _) rfl) rfl) rfl) rfl

theorem phiAdd_pihat_inv (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (g : Pihat) :
    TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p : BulkCover I.D => g • p) (phiAdd I) = phiAdd I := by
  obtain ⟨s, hs, hr⟩ := pihat_etaSigns g.2
  obtain ⟨-, -, h05, h13, h24, h012, h034, h235, h145⟩ := hr
  have hc : ∀ F : Fam, (fun p : BulkCover I.D ↦ cF I.P F (bulkProj I.D (g • p))) =
      fun p ↦ cF I.P F (bulkProj I.D p) := by
    intro F; funext p
    have := congrFun (kbulkProj_smul I.D g) p
    simp only [Function.comp] at this
    rw [this]
    exact aux2_cF_invariant I.P h23 F g.2 _
  have hc' : ∀ (F : Fam) (x : BulkCover I.D), cF I.P F (bulkProj I.D (g • x)) = cF I.P F (bulkProj I.D x) :=
    fun F x ↦ congrFun (hc F) x
  have hneg : ∀ ww : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3,
      TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p : BulkCover I.D => g • p) (-ww) =
        -TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p : BulkCover I.D => g • p) ww := by
    intro ww
    rw [← neg_one_smul ℝ ww, TauCeti.mpullback_smul, neg_one_smul]
  rw [phiAdd_eq_rough]
  simp only [TauCeti.mpullback_add, TauCeti.mpullback_sub, hneg, hc',
    TauCeti.mpullback_fun_smul, kTh_invariant I.D g hs 0 5 (by linarith), kTh_invariant I.D g hs 1 3 (by linarith),
    kTh_invariant I.D g hs 2 4 (by linarith), kE_invariant I.D g hs 0 1 2 (by linarith),
    kE_invariant I.D g hs 0 3 4 (by linarith), kE_invariant I.D g hs 2 3 5 (by linarith),
    kE_invariant I.D g hs 1 4 5 (by linarith)]

/-- Cut-off `0` for `g_s r_Y ≤ a`, `1` for `g_s r_Y ≥ b`. -/
noncomputable def cutPsi (P : Params) (AH : AtiyahHitchinData) (a b : ℝ) (q : CoreCover P AH) : ℝ :=
  1 - cutoff (1 + (P.gs * AH.r q.1.2 - a) / (b - a))

theorem cutPsi_zero {P : Params} {AH : AtiyahHitchinData} {a b : ℝ} (hab : a < b) {q : CoreCover P AH}
    (h : P.gs * AH.r q.1.2 ≤ a) : cutPsi P AH a b q = 0 := by
  unfold cutPsi
  have : cutoff (1 + (P.gs * AH.r q.1.2 - a) / (b - a)) = 1 := by
    refine fcC_cutoff_props.2.1 _ ?_
    have : (P.gs * AH.r q.1.2 - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  rw [this]; ring

theorem cutPsi_one {P : Params} {AH : AtiyahHitchinData} {a b : ℝ} (hab : a < b) {q : CoreCover P AH}
    (h : b ≤ P.gs * AH.r q.1.2) : cutPsi P AH a b q = 1 := by
  unfold cutPsi
  have : cutoff (1 + (P.gs * AH.r q.1.2 - a) / (b - a)) = 0 := by
    refine fcC_cutoff_props.2.2 _ ?_
    have : 1 ≤ (P.gs * AH.r q.1.2 - a) / (b - a) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  rw [this]; ring

theorem cutPsi_inv {P : Params} {AH : AtiyahHitchinData} (a b : ℝ) (g : coreGroup) (q : CoreCover P AH) :
    cutPsi P AH a b (g • q) = cutPsi P AH a b q := by
  unfold cutPsi
  rw [coe_smul_coreCover]
  simp only
  rw [AH.r_rot]

theorem cutPsi_smooth (P : Params) (AH : AtiyahHitchinData) {a b : ℝ} (hab : a < b)
    (ha : P.gs * AH.R₁ < a) : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (cutPsi P AH a b) := by
  have hpi : Continuous (fun q : CoreCover P AH ↦ AH.r q.1.2) :=
    AH.r_continuous.comp (continuous_snd.comp continuous_subtypeVal)
  intro q
  by_cases h : AH.R₁ < AH.r q.1.2
  · have hr : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (fun q : CoreCover P AH ↦ AH.r q.1.2) q := by
      have h1 : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ AH.r (q.1.2) :=
        (AHEndFacts.r_smooth_of_end AH).contMDiffAt
          (IsOpen.mem_nhds (isOpen_lt continuous_const AH.r_continuous) h)
      exact h1.comp q ((cc_contMDiff_pi2 P AH) q)
    have hg : ContDiff ℝ ∞ (fun t : ℝ ↦ 1 - cutoff (1 + (P.gs * t - a) / (b - a))) := by
      refine contDiff_const.sub (aux2_cutoff_contDiff.comp ?_)
      exact contDiff_const.add (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)
    exact (hg.contMDiff.contMDiffAt).comp q hr
  · push Not at h
    have hev : ∀ᶠ q' in nhds q, cutPsi P AH a b q' = 0 := by
      have hopen : IsOpen {q' : CoreCover P AH | P.gs * AH.r q'.1.2 < a} :=
        isOpen_lt (continuous_const.mul hpi) continuous_const
      have hq : q ∈ {q' : CoreCover P AH | P.gs * AH.r q'.1.2 < a} := by
        show P.gs * AH.r q.1.2 < a
        have : 0 < P.gs := P.gs_pos
        nlinarith
      filter_upwards [hopen.mem_nhds hq] with q' hq'
      exact cutPsi_zero hab (le_of_lt hq')
    exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

theorem hF_smooth_cover {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N : ℕ) (F : Fam) :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (fun p : BulkCover (Is N).D ↦ hF (Is N).P F (bulkProj (Is N).D p)) := by
  intro p
  have hb : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E6) ∞ (bulkProj (Is N).D) :=
    contMDiff_subtypeVal.comp ((Is N).D.proj_smooth.comp contMDiff_subtypeVal)
  have hy : 0 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) :=
    lt_trans (Is N).P.R_pos p.2
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, BulkTorsion.famOf i = F := by
    cases F
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have hcd := BulkTorsion.bt_hF_smooth hI N i _ hy
  have h1 : ContMDiffAt 𝓘(ℝ, E6) 𝓘(ℝ, ℝ) ∞ (BulkTorsion.hFi (Is N).P i) (bulkProj (Is N).D p) := by
    have := (hcd.contMDiffAt).comp (bulkProj (Is N).D p) (contMDiff_toE6 (bulkProj (Is N).D p))
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [Function.comp]
  have h2 : BulkTorsion.hFi (Is N).P i = hF (Is N).P F := by rw [← hi]; rfl
  rw [h2] at h1
  exact h1.comp p (hb p)

theorem cF_smooth_cover {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N : ℕ) (F : Fam) :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (fun p : BulkCover (Is N).D ↦ cF (Is N).P F (bulkProj (Is N).D p)) := by
  have hsum : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (fun p : BulkCover (Is N).D ↦
      ∑ F' ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F, hF (Is N).P F' (bulkProj (Is N).D p)) :=
    ContMDiff.sum fun F' _ ↦ hF_smooth_cover hI N F'
  exact contMDiff_const.add hsum

theorem phiAdd_smooth {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N : ℕ) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiAdd (Is N)) := by
  rw [phiAdd_eq_rough]
  rw [sub_eq_add_neg]
  exact ((((((kTh_smooth _ 0 5).neg.add (kTh_smooth _ 1 3).neg).add (kTh_smooth _ 2 4)).add
    ((kE_smooth _ 0 1 2).fun_smul (cF_smooth_cover hI N Fam.F0))).add
    ((kE_smooth _ 0 3 4).fun_smul (cF_smooth_cover hI N Fam.F3))).add
    ((kE_smooth _ 2 3 5).fun_smul (cF_smooth_cover hI N Fam.F1))).add
    ((kE_smooth _ 1 4 5).fun_smul (cF_smooth_cover hI N Fam.F2))


end Approx
end EinsteinSmallDiameter
