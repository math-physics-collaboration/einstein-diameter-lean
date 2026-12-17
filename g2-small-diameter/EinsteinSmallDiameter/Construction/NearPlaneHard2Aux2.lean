import EinsteinSmallDiameter.Construction.NearPlaneHard2Aux1
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux8
import EinsteinSmallDiameter.Construction.PrequantumAnalyticAux0

/-!
# Helpers of `NearPlaneHard2`: invariance of the radial gauge under the stabiliser

For `g ∈ Π_σ` and `T(n, X) = (coreN g n, S X)`, `S = diag(s₄, s₅, s₆)`: `A(T p) ∘ dT_p = A(p)` on `{‖X‖ < r₁}`, for a smooth
radial odd `A` with `dA = G(chartF)_* + c₀ Ω` and `G` invariant under `h = Φ_F g Φ_F⁻¹`.
-/

open scoped ContDiff Manifold
open Topology
namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

/-- the diagonal sign matrix `S = diag(s₄, s₅, s₆)` as a continuous linear map of `ℝ³` -/
noncomputable def nph2S (π : Equiv.Perm H) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => WithLp.toLp 2 ![s4 π * X 0, s5 π * X 1, s6 π * X 2]
      map_add' := fun X Y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c X => by ext i; fin_cases i <;> simp <;> ring }

theorem nph2S_apply (π : Equiv.Perm H) (X : E3) :
    nph2S π X = WithLp.toLp 2 ![s4 π * X 0, s5 π * X 1, s6 π * X 2] := rfl

theorem nph2S_norm {π : Equiv.Perm H} (hπ : π ∈ Pi) (X : E3) : ‖nph2S π X‖ = ‖X‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  congr 1
  rcases Pi_signs hπ with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ <;>
    simp [nph2S_apply, h4, h5, h6]

theorem nph2S_dotcross {π : Equiv.Perm H} (hπ : π ∈ Pi) (a b c : E3) :
    dotProduct (fun i => nph2S π a i) (crossProduct (fun i => nph2S π b i) (fun i => nph2S π c i)) =
      dotProduct (fun i => a i) (crossProduct (fun i => b i) (fun i => c i)) := by
  simp only [dotProduct, crossProduct, Fin.sum_univ_three, LinearMap.mk₂_apply, nph2S_apply]
  rcases Pi_signs hπ with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ <;>
    simp [h4, h5, h6] <;> ring

/-- the map `T(n, X) = (coreN g n, S X)` -/
noncomputable def nph2T (π : Equiv.Perm H) (p : E3 × E3) : E3 × E3 := (coreN π p.1, nph2S π p.2)

theorem nph2T_hasFDerivAt {π : Equiv.Perm H} (hπ : π ∈ coreGroup) (p : E3 × E3) :
    HasFDerivAt (nph2T π) ((fderiv ℝ (coreN π) p.1).comp (ContinuousLinearMap.fst ℝ E3 E3) |>.prod
      ((nph2S π).comp (ContinuousLinearMap.snd ℝ E3 E3))) p := by
  have h1 : HasFDerivAt (fun p : E3 × E3 => coreN π p.1) ((fderiv ℝ (coreN π) p.1).comp (ContinuousLinearMap.fst ℝ E3 E3)) p :=
    (((coreN_contDiff hπ).differentiable (by simp)) p.1).hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt
  have h2 : HasFDerivAt (fun p : E3 × E3 => nph2S π p.2) ((nph2S π).comp (ContinuousLinearMap.snd ℝ E3 E3)) p :=
    (nph2S π).hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt
  exact h1.prodMk h2

theorem nph2T_contDiff {π : Equiv.Perm H} (hπ : π ∈ coreGroup) : ContDiff ℝ ∞ (nph2T π) :=
  (((coreN_contDiff hπ).comp contDiff_fst).prodMk ((nph2S π).contDiff.comp contDiff_snd))

/-- `chartF ∘ T = h ∘ chartF`. -/
theorem nph2_chartF_T (P : Params) (Fm : Fam) {g : Equiv.Perm H} (hg : g ∈ coreGroup) (h : Equiv.Perm H)
    (hh : h = Phi Fm * g * (Phi Fm)⁻¹) (p : E3 × E3) :
    chartF P Fm (nph2T g p).1 (nph2T g p).2 = h (chartF P Fm p.1 p.2) := by
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hT := P.LT_pos
  subst hh
  have h1 : ∀ y : H, (Phi Fm)⁻¹ (Phi Fm y) = y := fun y => by simp
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  unfold chartF
  rw [h1, stab_prodChart hg]
  congr 1
  simp [prodChart, nph2T, nph2S_apply]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- the formal `F'`-term is invariant: `formAt G (h y) (A_h a) (A_h b) = formAt G y a b`. -/
theorem nph2_formAt_inv {G : Form2} (h : Pihat)
    (hG : ∀ (y : HcircOpens) (v : Fin 2 → E6),
      G.val (actPihat h y) (fun i => mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (actPihat h) y (v i)) = G.val y v)
    {Ah : E6 →L[ℝ] E6} (hA : ∀ (y : HcircOpens) (v : E6), mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (actPihat h) y v = Ah v)
    {y : H} (hy : y ∈ Hcirc) (a b : E6) :
    formAt G (h.1 y) (Ah a) (Ah b) = formAt G y a b := by
  have hhy : h.1 y ∈ Hcirc := Pihat_mapsTo_Hcirc h.2 hy
  unfold formAt
  rw [dif_pos hy, dif_pos hhy]
  have := hG ⟨y, hy⟩ ![a, b]
  have e : (⟨h.1 y, hhy⟩ : HcircOpens) = actPihat h ⟨y, hy⟩ := rfl
  rw [e]
  have h2 : (fun i => mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (actPihat h) ⟨y, hy⟩ ((![a, b] : Fin 2 → E6) i)) = ![Ah a, Ah b] := by
    funext i
    fin_cases i
    · exact hA _ a
    · exact hA _ b
  rw [h2] at this
  exact this

theorem nph2T_fderiv_apply {π : Equiv.Perm H} (hπ : π ∈ coreGroup) (p w : E3 × E3) :
    fderiv ℝ (nph2T π) p w = (fderiv ℝ (coreN π) p.1 w.1, nph2S π w.2) := by
  rw [(nph2T_hasFDerivAt hπ p).fderiv]
  rfl

/-- **Invariance of the radial gauge under the stabiliser.** -/
theorem nph2_A_invariant (P : Params) {G : Form2} (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ))
    (hA : ContDiffOn ℝ ∞ A {p | ‖p.2‖ < P.r1}) (hrad : ∀ n X, A (n, X) (0, X) = 0)
    (hodd : ∀ (n X : E3) (w : E3 × E3), ‖X‖ < P.r1 → A (n, -X) (w.1, -w.2) = - A (n, X) w)
    (c0 : ℝ) (Fm : Fam)
    (hdA : ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ A p u v - fderiv ℝ A p v u =
          formAt G (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) +
            c0 * solidAngleT p u v)
    {g : Equiv.Perm H} (hg : g ∈ coreGroup) (h : Pihat) (hh : h.1 = Phi Fm * g * (Phi Fm)⁻¹)
    (hG : ∀ (y : HcircOpens) (v : Fin 2 → E6),
      G.val (actPihat h y) (fun i => mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (actPihat h) y (v i)) = G.val y v) :
    ∀ p : E3 × E3, ‖p.2‖ < P.r1 → ∀ w : E3 × E3, A (nph2T g p) (fderiv ℝ (nph2T g) p w) = A p w := by
  have hgPi : g ∈ Pi := hg.1
  have hUo : IsOpen {p : E3 × E3 | ‖p.2‖ < P.r1} := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hTc := nph2T_contDiff hg
  have hTmaps : Set.MapsTo (nph2T g) {p : E3 × E3 | ‖p.2‖ < P.r1} {p | ‖p.2‖ < P.r1} := by
    intro p hp
    show ‖nph2S g p.2‖ < P.r1
    rw [nph2S_norm hgPi]; exact hp
  have hdT : ContDiff ℝ ∞ (fderiv ℝ (nph2T g)) := hTc.fderiv_right (m := ∞) (by simp)
  let om : E3 × E3 → (E3 × E3 →L[ℝ] ℝ) := fun p => (A (nph2T g p)).comp (fderiv ℝ (nph2T g) p) - A p
  have homc : ContDiffOn ℝ ∞ om {p | ‖p.2‖ < P.r1} :=
    ((hA.comp hTc.contDiffOn hTmaps).clm_comp hdT.contDiffOn).sub hA
  have homapp : ∀ p w, om p w = A (nph2T g p) (fderiv ℝ (nph2T g) p w) - A p w := fun p w => rfl
  have key : ∀ (n X : E3) (w : E3 × E3), ‖X‖ < P.r1 → om (n, X) w = 0 := by
    refine nph2_closed_odd_radial_zero om homc ?_ ?_ ?_
    · intro p hp0 hp u v
      have hpo : p ∈ {p : E3 × E3 | ‖p.2‖ < P.r1} := hp
      have hAd : ∀ q : E3 × E3, ‖q.2‖ < P.r1 → DifferentiableAt ℝ A q := fun q hq =>
        (hA.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hq)
      have hTp : ‖(nph2T g p).2‖ < P.r1 := hTmaps hpo
      have hTd : Differentiable ℝ (nph2T g) := hTc.differentiable (by simp)
      have hdTd : Differentiable ℝ (fderiv ℝ (nph2T g)) := hdT.differentiable (by simp)
      have omd : DifferentiableAt ℝ om p := (homc.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hpo)
      rw [nph2_fderiv_apply om p omd u v, nph2_fderiv_apply om p omd v u]
      -- the derivative of `q ↦ om q w`
      have hform : ∀ a w : E3 × E3, fderiv ℝ (fun q => om q w) p a =
          fderiv ℝ A (nph2T g p) (fderiv ℝ (nph2T g) p a) (fderiv ℝ (nph2T g) p w) +
            A (nph2T g p) (fderiv ℝ (fderiv ℝ (nph2T g)) p a w) - fderiv ℝ A p a w := by
        intro a w
        have h1 : HasFDerivAt (fun q => A (nph2T g q)) ((fderiv ℝ A (nph2T g p)).comp (fderiv ℝ (nph2T g) p)) p :=
          (hAd _ hTp).hasFDerivAt.comp p (hTd p).hasFDerivAt
        have h2 : HasFDerivAt (fun q => fderiv ℝ (nph2T g) q w) ((fderiv ℝ (fderiv ℝ (nph2T g)) p).flip w) p := by
          have := (hdTd p).hasFDerivAt.clm_apply (hasFDerivAt_const w p)
          simpa using this
        have h3 : HasFDerivAt (fun q => A q w) ((fderiv ℝ A p).flip w) p := by
          have := (hAd p hp).hasFDerivAt.clm_apply (hasFDerivAt_const w p)
          simpa using this
        have h4 := (h1.clm_apply h2).fun_sub h3
        have hfun : (fun q => om q w) = fun q => A (nph2T g q) (fderiv ℝ (nph2T g) q w) - A q w := rfl
        rw [hfun, h4.fderiv]
        simp
        ring
      have hsymT : ∀ a b : E3 × E3, fderiv ℝ (fderiv ℝ (nph2T g)) p a b = fderiv ℝ (fderiv ℝ (nph2T g)) p b a := fun a b =>
        (hTc.contDiffAt (x := p)).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) a b
      rw [hform u v, hform v u, hsymT u v]
      -- curvature identities at `T p` and at `p`
      have hdA1 := hdA (nph2T g p) (by
        have : ‖(nph2T g p).2‖ = ‖p.2‖ := nph2S_norm hgPi _
        rw [this]; exact hp0) hTp (fderiv ℝ (nph2T g) p u) (fderiv ℝ (nph2T g) p v)
      have hdA2 := hdA p hp0 hp u v
      obtain ⟨Ah, bh, hAh, hAm⟩ := actPihat_mfderiv h
      have hchart : (fun q : E3 × E3 => chartE6 P Fm (nph2T g q)) = fun q => Ah (chartE6 P Fm q) + bh := by
        funext q
        have := nph2_chartF_T P Fm hg h.1 hh q
        unfold chartE6
        rw [this, hAh]
      have hCd : Differentiable ℝ (chartE6 P Fm) := (npd6_contDiff_chartE6 P Fm).differentiable (by simp)
      have hder : ∀ a : E3 × E3, fderiv ℝ (chartE6 P Fm) (nph2T g p) (fderiv ℝ (nph2T g) p a) =
          Ah (fderiv ℝ (chartE6 P Fm) p a) := by
        intro a
        have h1 : HasFDerivAt (fun q : E3 × E3 => chartE6 P Fm (nph2T g q))
            ((fderiv ℝ (chartE6 P Fm) (nph2T g p)).comp (fderiv ℝ (nph2T g) p)) p :=
          (hCd _).hasFDerivAt.comp p (hTd p).hasFDerivAt
        have h2 : HasFDerivAt (fun q : E3 × E3 => Ah (chartE6 P Fm q) + bh) (Ah.comp (fderiv ℝ (chartE6 P Fm) p)) p :=
          (Ah.hasFDerivAt.comp p (hCd p).hasFDerivAt).add_const bh
        rw [hchart] at h1
        have := congrArg (fun L => L a) (h1.unique h2)
        simpa using this
      have hy : chartF P Fm p.1 p.2 ∈ Hcirc := npd6_chartF_mem_Hcirc P Fm p.1 p.2 hp0 hp
      have hF : formAt G (chartF P Fm (nph2T g p).1 (nph2T g p).2) (fderiv ℝ (chartE6 P Fm) (nph2T g p) (fderiv ℝ (nph2T g) p u))
          (fderiv ℝ (chartE6 P Fm) (nph2T g p) (fderiv ℝ (nph2T g) p v)) =
          formAt G (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) := by
        rw [hder u, hder v, nph2_chartF_T P Fm hg h.1 hh p]
        exact nph2_formAt_inv h hG hAm hy _ _
      have hΩ : solidAngleT (nph2T g p) (fderiv ℝ (nph2T g) p u) (fderiv ℝ (nph2T g) p v) = solidAngleT p u v := by
        unfold solidAngleT
        rw [nph2T_fderiv_apply hg, nph2T_fderiv_apply hg]
        simp only [nph2T]
        rw [nph2S_dotcross hgPi, nph2S_norm hgPi]
      rw [hF, hΩ] at hdA1
      linarith
    · intro n X hX
      rw [homapp, nph2T_fderiv_apply hg, hrad n X]
      simp only [map_zero, sub_zero]
      exact hrad (coreN g n) (nph2S g X)
    · intro n X w hX
      have hSX : ‖nph2S g X‖ < P.r1 := by rw [nph2S_norm hgPi]; exact hX
      rw [homapp, homapp, nph2T_fderiv_apply hg, nph2T_fderiv_apply hg]
      have e1 : nph2T g (n, -X) = (coreN g n, -nph2S g X) := by simp [nph2T]
      have e2 : nph2T g (n, X) = (coreN g n, nph2S g X) := rfl
      rw [e1, e2]
      simp only [map_neg]
      rw [hodd (coreN g n) (nph2S g X) (fderiv ℝ (coreN g) n w.1, nph2S g w.2) hSX, hodd n X w hX]
      ring
  intro p hp w
  have := key p.1 p.2 w hp
  rw [homapp] at this
  linarith

end EinsteinSmallDiameter.Construction.PrequantumCert
