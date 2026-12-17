import EinsteinSmallDiameter.Assembly.FormMetric
import EinsteinSmallDiameter.NearlyParallel.Statement
import EinsteinSmallDiameter.G2.HodgeStar
open scoped ContDiff Manifold RealInnerProductSpace
open Bundle Filter
namespace EinsteinSmallDiameter
namespace Assembly
open Existence

/-- The frame basis `(G⁻¹ eᵢ)` of `ℝ⁷` attached to an automorphism `G`. -/
noncomputable def frameBasis (G : E7 ≃L[ℝ] E7) : Module.Basis (Fin 7) ℝ E7 :=
  G2.eb.toBasis.map G.symm.toLinearEquiv

theorem frameBasis_apply (G : E7 ≃L[ℝ] E7) (i : Fin 7) : frameBasis G i = G.symm (E7.e i) := by
  simp [frameBasis, G2.eb_apply]

theorem map_map_aux {V W X : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup X] [Module ℝ X] (f : V ≃ₗ[ℝ] W) (g : W ≃ₗ[ℝ] X) (o : Orientation ℝ V (Fin 7)) :
    Orientation.map (Fin 7) g (Orientation.map (Fin 7) f o) =
      Orientation.map (Fin 7) (f.trans g) o := by
  rw [Orientation.map_trans]

/-- An automorphism fixing `φ₀` preserves the orientation `o7`. -/
theorem map_o7_of_pullAlt_phi0 (C : E7 ≃L[ℝ] E7)
    (hC : pullAlt (C : E7 →L[ℝ] E7) G2.phi0 = G2.phi0) :
    Orientation.map (Fin 7) C.toLinearEquiv G2.o7 = G2.o7 := by
  have hn := norm_apply_of_pullAlt_phi0 C hC
  have hψ := pullAlt_psi0_of_pullAlt_phi0 C hC
  let D : E7 ≃ₗᵢ[ℝ] E7 := { C.toLinearEquiv with norm_map' := hn }
  have hD : D.toLinearIsometry.toContinuousLinearMap = (C : E7 →L[ℝ] E7) := by ext v; rfl
  have hDe : D.toLinearEquiv = C.toLinearEquiv := rfl
  rcases Orientation.eq_or_eq_neg (Orientation.map (Fin 7) C.toLinearEquiv G2.o7) G2.o7
    (by rw [G2.finrank_E7.out]; simp) with h | h
  · exact h
  · exfalso
    have key := Orientation.formHodgeStar_compContinuousLinearMap (o := G2.o7) D
      (k := 3) (l := 4) (by rw [G2.finrank_E7.out]) (by rw [G2.finrank_E7.out]) G2.phi0
    rw [hDe, h, Orientation.formHodgeStar_neg_orientation, hD] at key
    have hphi : G2.phi0.compContinuousLinearMap (C : E7 →L[ℝ] E7) = G2.phi0 := hC
    rw [hphi, G2.hodgeStar_phi0] at key
    have hpsi : G2.psi0.compContinuousLinearMap (C : E7 →L[ℝ] E7) = G2.psi0 := hψ
    have h1 := DFunLike.congr_fun key ![E7.e 2, E7.e 3, E7.e 4, E7.e 5]
    have h2 := DFunLike.congr_fun hpsi ![E7.e 2, E7.e 3, E7.e 4, E7.e 5]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.neg_apply] at h1 h2
    rw [h2] at h1
    have h3 := G2.psi0_e 2 3 4 5
    have h4 : G2.psiC 2 3 4 5 = 1 := by decide
    rw [h3, h4] at h1
    norm_num at h1

theorem map_eb_orientation (G : E7 ≃L[ℝ] E7) :
    (frameBasis G).orientation = Orientation.map (Fin 7) G.symm.toLinearEquiv
      G2.eb.toBasis.orientation := by
  rw [frameBasis, Module.Basis.orientation_map]

/-- Two frames of the same positive form give the same orientation of the frame basis. -/
theorem frameBasis_orientation_eq {G G' : E7 ≃L[ℝ] E7}
    (h : pullAlt (G : E7 →L[ℝ] E7) stdPhi = pullAlt (G' : E7 →L[ℝ] E7) stdPhi) :
    (frameBasis G).orientation = (frameBasis G').orientation := by
  rw [stdPhi_eq_phi0] at h
  have hC := pullAlt_phi0_trans_symm h
  have h1 := map_o7_of_pullAlt_phi0 _ hC
  set C := G.symm.trans G' with hCdef
  have h5 : Orientation.map (Fin 7) C.symm.toLinearEquiv G2.o7 = G2.o7 := by
    rw [show C.symm.toLinearEquiv = C.toLinearEquiv.symm from rfl, ← Orientation.map_symm]
    exact (Equiv.symm_apply_eq _).2 h1.symm
  have h2 : Orientation.map (Fin 7) C.symm.toLinearEquiv G2.eb.toBasis.orientation =
      G2.eb.toBasis.orientation := by
    have h3 : G2.eb.toBasis.orientation = -G2.o7 := by rw [G2.o7]; exact (neg_neg (G2.eb.toBasis.orientation : Orientation ℝ E7 (Fin 7))).symm
    rw [h3, Orientation.map_neg, h5]
  rw [map_eb_orientation, map_eb_orientation]
  have h4 : G'.symm.toLinearEquiv = C.symm.toLinearEquiv.trans G.symm.toLinearEquiv := by
    ext v; simp [C]
  rw [h4, Orientation.map_trans, h2]


variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]

theorem contMDiffAt_coordForm (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3)
    (hφ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ) (x₀ : M) :
    ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, Alt 3) ∞ (fun x => (atPoint (k := 3) φ x).compContinuousLinearMap
      ((trivializationAt E7 (TangentSpace 𝓘(ℝ, E7) : M → Type) x₀).symmL ℝ x)) x₀ := by
  rw [TauCeti.isSmoothForm_def] at hφ
  have h1 := hφ x₀
  rw [contMDiffAt_section_iff x₀] at h1
  simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd] at h1
  exact h1

theorem orientation_eventually (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3)
    (hφ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ) (hpos : ∀ x, IsPositive (φ x)) (b : M) :
    ∀ᶠ x in nhds b, ∀ hx : x ∈ (trivializationAt E7 (TangentSpace 𝓘(ℝ, E7) : M → Type) b).baseSet,
      (trivializationAt E7 (TangentSpace 𝓘(ℝ, E7) : M → Type) b).mapOrientation (Fin 7) hx
        (-(frameBasis (frame (atPoint (k := 3) φ x))).orientation :
          Orientation ℝ (TangentSpace 𝓘(ℝ, E7) x) (Fin 7)) =
      (trivializationAt E7 (TangentSpace 𝓘(ℝ, E7) : M → Type) b).mapOrientation (Fin 7)
        (FiberBundle.mem_baseSet_trivializationAt' b)
        (-(frameBasis (frame (atPoint (k := 3) φ b))).orientation :
          Orientation ℝ (TangentSpace 𝓘(ℝ, E7) b) (Fin 7)) := by
  set e := trivializationAt E7 (TangentSpace 𝓘(ℝ, E7) : M → Type) b with he
  have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  -- the coordinate form
  let w : M → Alt 3 := fun x => (atPoint (k := 3) φ x).compContinuousLinearMap (e.symmL ℝ x)
  have hwc : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, Alt 3) ∞ w b := contMDiffAt_coordForm φ hφ b
  -- reading the orientation in the chart
  have key : ∀ x (hx : x ∈ e.baseSet) (G : E7 ≃L[ℝ] E7),
      pullAlt (G : E7 →L[ℝ] E7) stdPhi = w x →
      e.mapOrientation (Fin 7) hx
        (-(frameBasis (frame (atPoint (k := 3) φ x))).orientation :
          Orientation ℝ (TangentSpace 𝓘(ℝ, E7) x) (Fin 7)) = -(frameBasis G).orientation := by
    intro x hx G hG
    refine (Bundle.Trivialization.mapOrientation_neg e hx _).trans (congrArg Neg.neg ?_)
    have hA : atPoint (k := 3) φ x = pullAlt ((frame (atPoint (k := 3) φ x) : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi :=
      frame_spec (hpos x)
    set A := frame (atPoint (k := 3) φ x) with hAdef
    set Q := e.continuousLinearEquivAt ℝ x hx with hQ
    have hH : pullAlt ((Q.symm.trans A : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi = w x := by
      ext v
      have hs : ∀ u, Q.symm u = e.symmL ℝ x u := fun u =>
        congrFun (Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ) e hx) u
      have h5 : (atPoint (k := 3) φ x) (fun i => e.symmL ℝ x (v i)) =
          stdPhi (fun i => A (e.symmL ℝ x (v i))) :=
        congrArg (fun ξ : Alt 3 => ξ (fun i => e.symmL ℝ x (v i))) hA
      have h6 : (fun i => A (Q.symm (v i))) = fun i => A (e.symmL ℝ x (v i)) :=
        funext fun i => by rw [hs]
      show stdPhi (fun i => A (Q.symm (v i))) = _
      rw [h6]
      exact h5.symm
    have h1 : pullAlt ((Q.symm.trans A : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi =
        pullAlt (G : E7 →L[ℝ] E7) stdPhi := hH.trans hG.symm
    have h2 := frameBasis_orientation_eq h1
    rw [← h2, map_eb_orientation (G := Q.symm.trans A)]
    show Orientation.map (Fin 7) (e.linearEquivAt ℝ x hx) (frameBasis A).orientation = _
    rw [map_eb_orientation A]
    have h3 : ((Q.symm.trans A).symm).toLinearEquiv =
        A.symm.toLinearEquiv.trans (e.linearEquivAt ℝ x hx) := rfl
    rw [h3]
    exact map_map_aux _ _ _
  have hwpos : IsPositive (w b) := by
    let B₀ : E7 ≃L[ℝ] E7 := (e.continuousLinearEquivAt ℝ b hb).symm
    have hB : (B₀ : E7 →L[ℝ] E7) = e.symmL ℝ b :=
      Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) e hb
    have := isPositive_pullAlt (hpos b) B₀
    rw [hB] at this
    exact this
  obtain ⟨U, hU, F, hF, hFw⟩ := exists_local_frame hwpos
  have hι : Fintype.card (Fin 7) = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out]; simp
  have hwcont : ContinuousAt w b := hwc.continuousAt
  have hFc : ContinuousAt F (w b) := (hF.contDiffAt hU).continuousAt
  have hev1 : ∀ᶠ x in nhds b, w x ∈ U := hwcont.eventually_mem hU
  have hev2 : e.baseSet ∈ nhds b := e.open_baseSet.mem_nhds hb
  obtain ⟨Gb, hGb, hwGb⟩ := hFw (w b) (mem_of_mem_nhds hU)
  let u : (E7 →L[ℝ] E7)ˣ := ⟨Gb, Gb.symm, by ext v; simp, by ext v; simp⟩
  have hinv : ContinuousAt (fun T : E7 →L[ℝ] E7 => ContinuousLinearMap.inverse T) (F (w b)) := by
    rw [← hGb, ← ContinuousLinearMap.ringInverse_eq_inverse]
    exact NormedRing.inverse_continuousAt u
  have hL : ContinuousAt (fun x => ContinuousLinearMap.inverse (F (w x))) b :=
    ContinuousAt.comp (f := fun x => F (w x)) (x := b) hinv (hFc.comp hwcont)
  have hev3 := Orientation.eventually_map_eq_map_of_continuousAt (X := M) (x₀ := b) hι
    G2.eb.toBasis.orientation (f₀ := Gb.symm)
    (L := fun x => ContinuousLinearMap.inverse (F (w x))) (fun _ => hL)
    (by rw [← hGb, ContinuousLinearMap.inverse_equiv])
  filter_upwards [hev1, hev3] with x hxU hmap hx
  obtain ⟨G, hG, hwG⟩ := hFw (w x) hxU
  rw [key x hx G hwG.symm, key b hb Gb hwGb.symm, map_eb_orientation, map_eb_orientation (G := Gb)]
  refine congrArg Neg.neg ?_
  exact hmap G.symm (by rw [← hG, ContinuousLinearMap.inverse_equiv])

theorem exists_orientation (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3)
    (hφ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ) (hpos : ∀ x, IsPositive (φ x)) :
    ∃ o : TauCeti.Manifold.Orientation 𝓘(ℝ, E7) M (Fin 7), ∀ x,
      o.orientationAt x =
        (-(frameBasis (frame (atPoint (k := 3) φ x))).orientation : Orientation ℝ (TangentSpace 𝓘(ℝ, E7) x) (Fin 7)) := by
  have hι : Fintype.card (Fin 7) = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out]; simp
  let vbo : TauCeti.VectorBundleOrientation E7 (TangentSpace 𝓘(ℝ, E7) : M → Type) (Fin 7) :=
    ⟨fun x => (-(frameBasis (frame (atPoint (k := 3) φ x))).orientation :
        Orientation ℝ (TangentSpace 𝓘(ℝ, E7) x) (Fin 7)), fun b => ?_⟩
  · refine ⟨TauCeti.Manifold.Orientation.ofVectorBundleOrientation G2.o7 hι vbo, fun x => ?_⟩
    rw [TauCeti.Manifold.Orientation.orientationAt_ofVectorBundleOrientation]
    rfl
  · exact orientation_eventually φ hφ hpos b

end Assembly
end EinsteinSmallDiameter
