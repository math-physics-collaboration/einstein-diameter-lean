import EinsteinSmallDiameter.Approx.AtlasCptAux15

/-!
# Core compact pieces: `RefPhi` under precomposition with a linear isometry of `E7`

`acpt_refPhi_isometry'` (the Hölder-norm version): the constant becomes `36 A₀` (the Hölder norm is controlled through the jets, which are
invariant under linear isometries), and `Ψ` has to be differentiable at the points `P y`, `y` in the unit ball.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle

namespace EinsteinSmallDiameter
namespace Approx
namespace AtlasCpt16

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 CoreFrame AtlasCpt15

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- A Hölder bound `≤ A` bounds every jet `‖D^i f x‖ ≤ A`, `i ≤ j`, `x ∈ s`. -/
theorem jets_of_holder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E7} {f : E7 → F} {j : ℕ}
    {A : ℝ} (hA : 0 ≤ A) (h : holderENormOn j 0 s f ≤ ENNReal.ofReal A) :
    ∀ i ≤ j, ∀ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ ≤ A := by
  intro i hi x hx
  have h1 : ‖iteratedFDeriv ℝ i f x‖ₑ ≤ ENNReal.ofReal A := by
    refine le_trans ?_ h
    unfold holderENormOn
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ ⨆ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ₑ)
      (fun _ _ ↦ bot_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
    exact le_iSup₂ (f := fun x (_ : x ∈ s) ↦ ‖iteratedFDeriv ℝ i f x‖ₑ) x hx
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hA).1 h1

/-- `pullAlt P` as a continuous linear map of `Alt 3`. -/
noncomputable def pullL (P : E7 →L[ℝ] E7) : Alt 3 →L[ℝ] Alt 3 :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (ι := Fin 3) P

theorem pullL_apply (P : E7 →L[ℝ] E7) (w : Alt 3) : pullL P w = pullAlt P w := rfl

theorem pullL_norm_le (P : E7 ≃ₗᵢ[ℝ] E7) : ‖pullL (P : E7 →L[ℝ] E7)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  have h := ContinuousAlternatingMap.norm_compContinuousLinearMap_le w (P : E7 →L[ℝ] E7)
  have hP : ‖(P : E7 →L[ℝ] E7)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp
  have h3 : ‖(P : E7 →L[ℝ] E7)‖ ^ Fintype.card (Fin 3) ≤ 1 := pow_le_one₀ (norm_nonneg _) hP
  calc ‖pullL (P : E7 →L[ℝ] E7) w‖ ≤ ‖w‖ * ‖(P : E7 →L[ℝ] E7)‖ ^ Fintype.card (Fin 3) := h
    _ ≤ ‖w‖ * 1 := by gcongr
    _ = 1 * ‖w‖ := by ring

theorem jb_clm_ball_gen {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : E7 →L[ℝ] V) :
    JB 3 (ball (0 : E7) 1) (fun p ↦ L p) ‖L‖ := by
  have h1 : JB 2 (ball (0 : E7) 1) (_root_.fderiv ℝ (fun p : E7 ↦ L p)) ‖L‖ := by
    have : (_root_.fderiv ℝ (fun p : E7 ↦ L p)) = fun _ ↦ L := funext fun x ↦ L.fderiv
    rw [this]
    exact JB.const _ L
  have h2 := JB.of_fderiv (n := 2) isOpen_ball (f := fun p : E7 ↦ L p) (c := ‖L‖) (c₀ := ‖L‖)
    (L.contDiff.contDiffOn) (fun x hx ↦ by
      have : ‖x‖ < 1 := by simpa using hx
      calc ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
        _ ≤ ‖L‖ * 1 := by gcongr
        _ = ‖L‖ := mul_one _) h1
  simpa using h2

theorem iter_clm_le (P : E7 ≃ₗᵢ[ℝ] E7) {x : E7} (hx : x ∈ ball (0 : E7) 1) {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (fun p : E7 ↦ (P : E7 →L[ℝ] E7) p) x‖ ≤ 1 := by
  refine ((jb_clm_ball_gen (P : E7 →L[ℝ] E7)).2 j hj3 x hx).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simp

/-- **S1.** `RefPhi` is invariant, up to the constant `36`, under precomposition with a linear isometry of `E7`. -/
theorem acpt_refPhi_isometry' {X : Type} [TopologicalSpace X] [ChartedSpace E7 X]
    (φr : TauCeti.RoughForm 𝓘₇ X ℝ 3) (Ψ : E7 → X) (P : E7 ≃ₗᵢ[ℝ] E7) (s A₀ : ℝ) (hA : 0 < A₀)
    (hΨ : ∀ y ∈ ball (0 : E7) 1, MDifferentiableAt 𝓘₇ 𝓘₇ Ψ (P y))
    (h : RefPhi φr Ψ s A₀) : RefPhi φr (Ψ ∘ P) s (36 * A₀) := by
  obtain ⟨hcd, hho, hpos⟩ := h
  have hmaps : Set.MapsTo (fun p : E7 ↦ (P : E7 →L[ℝ] E7) p) (ball (0 : E7) 1) (ball (0 : E7) 1) := fun p hp ↦ by
    simpa using hp
  have hread : ∀ y ∈ ball (0 : E7) 1, s⁻¹ ^ 3 • chartReading (Ψ ∘ P) φr y =
      pullAlt (P : E7 →L[ℝ] E7) (s⁻¹ ^ 3 • chartReading Ψ φr (P y)) := by
    intro y hy
    have hPd : MDifferentiableAt 𝓘₇ 𝓘₇ (fun p : E7 ↦ (P : E7 →L[ℝ] E7) p) y :=
      (P : E7 →L[ℝ] E7).differentiableAt.mdifferentiableAt
    have hc := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₇) y (hΨ y hy) hPd
    have hd : mfderiv 𝓘₇ 𝓘₇ (⇑P) y = (P : E7 →L[ℝ] E7) := by
      rw [mfderiv_eq_fderiv]; exact (P : E7 →L[ℝ] E7).fderiv
    have hc' : mfderiv 𝓘₇ 𝓘₇ (Ψ ∘ ⇑P) y = (mfderiv 𝓘₇ 𝓘₇ Ψ (P y)).comp (P : E7 →L[ℝ] E7) := by
      have := hc
      rw [hd] at this
      exact this
    ext v
    simp only [chartReading, hc', pullAlt_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    rfl
  have hJBF : JB 3 (ball (0 : E7) 1) (fun y ↦ s⁻¹ ^ 3 • chartReading Ψ φr y) A₀ :=
    ⟨hcd, jets_of_holder hA.le hho⟩
  have hcomp := jbComp' (n := 3) (d := 1) (C := A₀) isOpen_ball isOpen_ball hcd
    (P : E7 →L[ℝ] E7).contDiff.contDiffOn
    (fun x hx j hj1 hj3 ↦ iter_clm_le P hx hj1 hj3) hmaps hA.le
    (fun x hx i hi ↦ hJBF.2 i hi _ (hmaps hx))
  have hL := hcomp.clm isOpen_ball (pullL (P : E7 →L[ℝ] E7))
  have hJBG : JB 3 (ball (0 : E7) 1) (fun y ↦ s⁻¹ ^ 3 • chartReading (Ψ ∘ P) φr y) (6 * A₀) := by
    refine ((hL.mono le_rfl ?_).congr isOpen_ball (fun y hy ↦ ?_))
    · calc ‖pullL (P : E7 →L[ℝ] E7)‖ * ((3 : ℕ).factorial * A₀ * (max (1 : ℝ) 1) ^ 3) ≤
          1 * ((3 : ℕ).factorial * A₀ * (max (1 : ℝ) 1) ^ 3) := by gcongr; exact pullL_norm_le P
        _ = 6 * A₀ := by norm_num [Nat.factorial]
    · rw [hread y hy]; rfl
  refine ⟨hJBG.1, ?_, fun y hy ↦ ?_⟩
  · refine (ShellReduceAux7.holder_of_jets (by positivity) hJBG.2).trans (ENNReal.ofReal_le_ofReal ?_)
    push_cast; linarith
  · obtain ⟨hp1, hp2⟩ := hpos (P y) (by simpa using hy)
    rw [hread y hy]
    constructor
    · exact csAux_isPositive_pullAlt hp1 P.toContinuousLinearEquiv
    · intro v
      obtain ⟨A, hAe⟩ := hp1
      have e1 : pullAlt (P : E7 →L[ℝ] E7) (s⁻¹ ^ 3 • chartReading Ψ φr (P y)) =
          pullAlt (((P.toContinuousLinearEquiv.trans A : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7) stdPhi := by
        rw [hAe]
        ext w
        rfl
      rw [e1, norm_frame_apply_eq]
      have e2 := hp2 (P v)
      rw [hAe, norm_frame_apply_eq] at e2
      have hn : ‖P v‖ = ‖v‖ := P.norm_map v
      rw [hn] at e2
      calc (36 * A₀)⁻¹ * ‖v‖ ^ 2 ≤ A₀⁻¹ * ‖v‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact inv_anti₀ hA (by linarith)
        _ ≤ _ := e2

end AtlasCpt16
end Approx
end EinsteinSmallDiameter
