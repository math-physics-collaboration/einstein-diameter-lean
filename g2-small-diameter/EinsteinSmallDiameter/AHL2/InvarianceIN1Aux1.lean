import EinsteinSmallDiameter.AHL2.AnalysisLeaves

/-!
# Lemmas IN1 (`Pform_Ls`) and IN2 (`Pform_Q8`)

`P(z) = (param^* β)_z`. Both lemmas are the chain rule for `param ∘ q = f ∘ param` on the open set
`{|z|² > π}`, with `q` real-linear:
* IN1: `q = Ls j s` (an `SU(2)` lift of `rotSO3 j s`, `ModelLeaves.Ls_spec`), `f = rot (rotSO3 j s)` (`param_rot`),
  and the invariance `f^* β = β`;
* IN2: `q = i·` and `q = J`, `f = id`, from `param_eq_iff` (`Q8Rel`, `k = 1` resp. `k = 0` with the `J` branch).
  The `J` case is the one that uses the quotient by `Q₈` beyond the circle `i`: on the double cover only
  `i` identifies points. Adapted from `AHClassical/TransferE12Aux1.lean` (`dRot_dparam`), for
  `G : AtiyahHitchinGeometry`.
-/

open scoped ContDiff Manifold ComplexConjugate
open Bundle

namespace EinsteinSmallDiameter.AHL2.InvarianceIN1Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (G : AtiyahHitchinGeometry)

/-- The principal set `{z ∈ ℂ² | |z|² > π}` is open. -/
lemma isOpen_principal : IsOpen {z : C2 | Real.pi < sqNorm z} := by
  have : Continuous sqNorm := by
    unfold sqNorm
    fun_prop
  exact isOpen_lt continuous_const this

/-- `param` is differentiable at principal points. -/
lemma mdiff_param {z : C2} (hz : Real.pi < sqNorm z) : MDifferentiableAt 𝓘(ℝ, C2) 𝓘₄ G.param z :=
  (G.param_smooth.contMDiffAt (isOpen_principal.mem_nhds hz)).mdifferentiableAt (by simp)

/-- Evaluation of `P(z)` on a pair: `P(z)(v, w) = β_{param z}(d param_z v, d param_z w)`. -/
lemma Pform_pair (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) (z v w : C2) :
    Pform G β z ![v, w] =
      β.val (G.param z) ![mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z v, mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z w] := by
  unfold Pform
  exact congrArg (β.val (G.param z)) (by funext i; fin_cases i <;> rfl)

/-- Moving the base point of a two-form along an equality of points. -/
lemma val_congr_pt (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) {y₁ y₂ : G.Y} (h : y₁ = y₂) (a b : E4) :
    β.val y₁ ![a, b] = β.val y₂ ![a, b] := by
  subst h; rfl

/-- The chain rule: `d f (d param_z v) = d param_{qz} (q v)` when `param ∘ q = f ∘ param` on the
principal set. -/
theorem df_dparam (f : G.Y → G.Y) (q : C2 →L[ℝ] C2)
    (hrel : ∀ z', Real.pi < sqNorm z' → G.param (q z') = f (G.param z'))
    {z : C2} (hz : Real.pi < sqNorm z) (hqz : Real.pi < sqNorm (q z))
    (hf : MDifferentiableAt 𝓘₄ 𝓘₄ f (G.param z)) (v : C2) :
    (mfderiv 𝓘₄ 𝓘₄ f (G.param z) (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z v) : E4) =
      mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param (q z) (q v) := by
  have heq : (f ∘ G.param) =ᶠ[nhds z] (G.param ∘ q) := by
    filter_upwards [isOpen_principal.mem_nhds hz] with z' hz'
    exact (hrel z' hz').symm
  have h1 := mfderiv_comp z hf (mdiff_param G hz)
  have h2 := ((mdiff_param G hqz).hasMFDerivAt.comp z
    (hasMFDerivAt_iff_hasFDerivAt.mpr q.hasFDerivAt)).mfderiv
  have e1 : (mfderiv 𝓘(ℝ, C2) 𝓘₄ (f ∘ G.param) z v : E4) =
      mfderiv 𝓘₄ 𝓘₄ f (G.param z) (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z v) := by rw [h1]; rfl
  have e2 : (mfderiv 𝓘(ℝ, C2) 𝓘₄ (f ∘ G.param) z v : E4) =
      (mfderiv 𝓘(ℝ, C2) 𝓘₄ (G.param ∘ q) z v : E4) := by rw [heq.mfderiv_eq]; rfl
  have e3 : (mfderiv 𝓘(ℝ, C2) 𝓘₄ (G.param ∘ q) z v : E4) =
      mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param (q z) (q v) := by rw [h2]; rfl
  exact e1.symm.trans (e2.trans e3)

/-- The chain rule for a deck transformation: `d param_z v = d param_{qz} (q v)` when `param ∘ q = param`
on the principal set. -/
theorem dparam_deck (q : C2 →L[ℝ] C2) (hrel : ∀ z', Real.pi < sqNorm z' → G.param (q z') = G.param z')
    {z : C2} (hz : Real.pi < sqNorm z) (hqz : Real.pi < sqNorm (q z)) (v : C2) :
    (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z v : E4) = mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param (q z) (q v) := by
  have heq : G.param =ᶠ[nhds z] (G.param ∘ q) := by
    filter_upwards [isOpen_principal.mem_nhds hz] with z' hz'
    exact (hrel z' hz').symm
  have h2 := ((mdiff_param G hqz).hasMFDerivAt.comp z
    (hasMFDerivAt_iff_hasFDerivAt.mpr q.hasFDerivAt)).mfderiv
  have e2 : (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z v : E4) =
      (mfderiv 𝓘(ℝ, C2) 𝓘₄ (G.param ∘ q) z v : E4) := by rw [heq.mfderiv_eq]; rfl
  have e3 : (mfderiv 𝓘(ℝ, C2) 𝓘₄ (G.param ∘ q) z v : E4) =
      mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param (q z) (q v) := by rw [h2]; rfl
  exact e2.trans e3

/-- `P` is invariant under a deck transformation `q` of `param` on the principal set. -/
theorem Pform_deck (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) (q : C2 →L[ℝ] C2)
    (hrel : ∀ z', Real.pi < sqNorm z' → G.param (q z') = G.param z')
    (hq : ∀ z', sqNorm (q z') = sqNorm z') {z : C2} (hz : Real.pi < sqNorm z) (v w : C2) :
    Pform G β (q z) ![q v, q w] = Pform G β z ![v, w] := by
  have hqz : Real.pi < sqNorm (q z) := by rw [hq]; exact hz
  rw [Pform_pair, Pform_pair, ← dparam_deck G q hrel hz hqz v, ← dparam_deck G q hrel hz hqz w]
  exact val_congr_pt G β (hrel z hz) _ _

/-- **Lemma IN1**: `P(Ls j s z)(Ls j s v, Ls j s w) = P(z)(v, w)` under rotation invariance of `β`. -/
theorem Pform_Ls' (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (hinv : ∀ (j : Fin 3) (s : ℝ), TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) β.val = β.val)
    (j : Fin 3) (s : ℝ) {z : C2} (hz : Real.pi < sqNorm z) (v w : C2) :
    Pform G β (Ls j s z) ![Ls j s v, Ls j s w] = Pform G β z ![v, w] := by
  obtain ⟨L, hL, h1, h2, h3, h4⟩ := ModelLeaves.Ls_spec j s
  simp only [← hL]
  have hrot : ∀ z', Real.pi < sqNorm z' → G.param (L z') = G.rot (rotSO3 j s) (G.param z') :=
    fun z' hz' ↦ G.param_rot L (rotSO3 j s) h1 h2 h3 h4 z' hz'
  have hLz : Real.pi < sqNorm (L z) := by rw [h1]; exact hz
  have hf : MDifferentiableAt 𝓘₄ 𝓘₄ (G.rot (rotSO3 j s)) (G.param z) :=
    ((G.rot_smooth _).contMDiffAt).mdifferentiableAt (by simp)
  rw [Pform_pair, Pform_pair, ← df_dparam G _ L hrot hz hLz hf v, ← df_dparam G _ L hrot hz hLz hf w]
  refine (val_congr_pt G β (hrot z hz) _ _).trans ?_
  have hp := congrArg (fun F ↦ F (G.param z) ![mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z v,
    mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z w]) (hinv j s)
  simp only [TauCeti.mpullback_apply_pair] at hp
  exact hp

/-- Multiplication by `i` as a real-linear map of `ℂ²`. -/
noncomputable def IL : C2 →L[ℝ] C2 := (Complex.I • ContinuousLinearMap.id ℂ C2).restrictScalars ℝ

lemma IL_apply (z : C2) : IL z = Complex.I • z := by simp [IL]

/-- The quaternionic `J(z₁, z₂) = (−z̄₂, z̄₁)` as a real-linear map of `ℂ²`. -/
noncomputable def JL : C2 →L[ℝ] C2 :=
  (-(Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).prod
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

lemma JL_apply (z : C2) : JL z = Jq z := by
  simp [JL, Jq, EndModel.J]

lemma sqNorm_I (z : C2) : sqNorm (Complex.I • z) = sqNorm z := by
  simp [sqNorm, Complex.normSq_mul, Complex.normSq_I]

lemma sqNorm_Jq (z : C2) : sqNorm (Jq z) = sqNorm z := by
  simp [sqNorm, Jq, EndModel.J, add_comm]

/-- **Lemma IN2**: `P` is invariant under `i·` and under `J` (the deck group `Q₈` of `param`). -/
theorem Pform_Q8' (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) {z : C2} (hz : Real.pi < sqNorm z) (v w : C2) :
    Pform G β (Complex.I • z) ![Complex.I • v, Complex.I • w] = Pform G β z ![v, w] ∧
      Pform G β (Jq z) ![Jq v, Jq w] = Pform G β z ![v, w] := by
  constructor
  · have hrel : ∀ z', Real.pi < sqNorm z' → G.param (IL z') = G.param z' := fun z' hz' ↦ by
      rw [IL_apply]
      refine ((G.param_eq_iff z' (Complex.I • z') hz' (by rw [sqNorm_I]; exact hz')).mpr
        ⟨1, Or.inl (by simp)⟩).symm
    have := Pform_deck G β IL hrel (fun z' ↦ by rw [IL_apply, sqNorm_I]) hz v w
    simpa only [IL_apply] using this
  · have hrel : ∀ z', Real.pi < sqNorm z' → G.param (JL z') = G.param z' := fun z' hz' ↦ by
      rw [JL_apply]
      refine ((G.param_eq_iff z' (Jq z') hz' (by rw [sqNorm_Jq]; exact hz')).mpr
        ⟨0, Or.inr (by simp)⟩).symm
    have := Pform_deck G β JL hrel (fun z' ↦ by rw [JL_apply, sqNorm_Jq]) hz v w
    simpa only [JL_apply] using this

end EinsteinSmallDiameter.AHL2.InvarianceIN1Aux1
