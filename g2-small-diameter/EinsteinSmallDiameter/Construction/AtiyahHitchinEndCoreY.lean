import EinsteinSmallDiameter.Construction.AtiyahHitchin
import EinsteinSmallDiameter.Existence.CoreY
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAux
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxDist
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxVol
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxBarrier
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurv
import EinsteinSmallDiameter.Construction.AtiyahHitchinXiAux1
import EinsteinSmallDiameter.Construction.AtiyahHitchinXiAux2
import EinsteinSmallDiameter.Construction.AtiyahHitchinXiAux3
import EinsteinSmallDiameter.Construction.AtiyahHitchinXiAux4
import EinsteinSmallDiameter.Construction.AtiyahHitchinXiAux5

/-!
# Consequences of the package for the core analysis: `CoreY` with no assumption of its own

Every hypothesis-like field of `Existence.CoreY` is stated here as a consequence of `AtiyahHitchinData` (which
contains the end clause AH4 and the smoothness `rot_gen_smooth` of the rotation subgroups), and `CoreY` is
assembled in `coreYOfEnd`. 
**The strictly subharmonic function** (`CoreY.Φ`) is `Φ = |ξ₀|²`, `ξ₀` the generator of the
rotations about the first axis: Bochner with `Ric = 0` gives `ΔΦ = 2|∇ξ₀|²`, and `L_{ξ₀}W₁ = W₂` with `∇W = 0`
gives `I₁B − BI₁ = I₂` for `B = ∇ξ₀`, whence `|B|²_{HS} ≥ 1` and `ΔΦ ≥ 2`. Constant and sign as on
the Taub–NUT model (`Δ|ξ₀|² = 2|B|² ≥ 2`, equality at `t = 4`).
-/

open Filter Set Bundle MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace EinsteinSmallDiameter.Construction.AHEndFacts

open EinsteinSmallDiameter.Construction AHEndModel AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (AH : AtiyahHitchinData)

/-! ### (Y1′): the fields of `CoreY` that come from the end -/

/-- `Y` is not compact: `r` is continuous and unbounded (`r(endMap z) = |z|²`). -/
theorem noncompact_of_end : NoncompactSpace AH.Y := by
  constructor
  intro hc
  have : CompactSpace AH.Y := isCompact_univ_iff.1 hc
  obtain ⟨M, hM⟩ := (isCompact_univ.image AH.r_continuous).bddAbove
  obtain ⟨z, hz⟩ : ∃ z : C2, sqNorm z = max M AH.R₁ + 1 := by
    refine ⟨(((Real.sqrt (max M AH.R₁ + 1) : ℝ) : ℂ), 0), ?_⟩
    rw [sqNorm_ofReal, Real.sq_sqrt (by linarith [AH.two_lt_R₁, le_max_right M AH.R₁])]
  have hz' : AH.R₁ < sqNorm z := by rw [hz]; linarith [le_max_right M AH.R₁]
  have := hM ⟨AH.endMap z, trivial, rfl⟩
  rw [AH.r_endMap z hz', hz] at this
  linarith [le_max_left M AH.R₁]

/-- `r` is smooth on `{r > R₁}`: locally `r = |·|² ∘ endMap⁻¹` with a smooth local inverse
(`endMap_localDiffeo`, `r_endMap`, `endMap_surj`). -/
theorem r_smooth_of_end : ContMDiffOn 𝓘₄ 𝓘(ℝ, ℝ) ∞ AH.r {y | AH.R₁ < AH.r y} := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := AH.endMap_surj y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hloc := AH.endMap_localDiffeo ⟨z, hz⟩
  refine (hloc.contMDiffAt_comp_iff (m := ∞) le_rfl (g := AH.r)).1 ?_
  have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
  have hsm : ContMDiff 𝓘(ℝ, C2) 𝓘(ℝ, ℝ) ∞ sqNorm := by
    rw [contMDiff_iff_contDiff]
    unfold sqNorm
    simp only [Complex.normSq_apply]
    have h1 : ContDiff ℝ ∞ (fun z : C2 => z.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun z : C2 => z.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
    have h3 : ContDiff ℝ ∞ (fun z : C2 => z.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
    have h4 : ContDiff ℝ ∞ (fun z : C2 => z.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
    exact ((h1.mul h1).add (h2.mul h2)).add ((h3.mul h3).add (h4.mul h4))
  refine hsm.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hz] with w hw
  exact AH.r_endMap w hw

/-- `dist(y₀, y) ≤ C(1 + r(y))`. Proof: `{r ≤ 2R₁ + 4}` is compact (`r_tendsto`); beyond it,
the radial curve `τ ↦ endMap(τz)` has `g_Y`-length `≤ 2|z|²` by `metric_close` at order `0`
(`g_TN(∂_τ, ∂_τ) = V |d|x|/dτ|²`, `V ≤ 1`). First prove that `pullMetric endMap` is smooth (`endMap_smooth`,
`isContMDiffRiemannianBundle`), since `iteratedFDeriv` is `0` for non-differentiable functions. -/
theorem dist_le_of_end : ∃ (y₀ : AH.Y) (Cd : ℝ), ∀ y, dist y₀ y ≤ Cd * (1 + AH.r y) := by
  exact AHEndAux.dist_le_end AH

/-- `|Rm(u,v)w| ≤ C r⁻³ |u||v||w|` on the end (Riemannian norms). Proof: compare with `g_TN`
(`metric_close`, `k ≤ 2`; conversion factors `t^{±1/2}`); Taub–NUT: `|Rm|²_{g_TN} = 96/(t−2)⁶`. -/
theorem curv_le_of_end : ∃ R₀ Crm : ℝ, ∀ y, R₀ ≤ AH.r y → ∀ u v w : TangentSpace 𝓘₄ y,
    ‖(CovariantDerivative.leviCivitaConnection 𝓘₄ AH.Y).curvatureTensor y u v w‖ ≤
      Crm * AH.r y ^ (-3 : ℝ) * ‖u‖ * ‖v‖ * ‖w‖ := by
  exact AHEndAux.curv_le_end AH

/-- The barrier `Δ(r^{-β}) ≤ −c r^{-β−2}` far out: `Δ_TN t^{-β} = −V⁻¹β(1−β)t^{-β−2}`
(Gibbons–Hawking), perturbed by `O(e^{−ct})` relative terms (`metric_close`, `k ≤ 2`). -/
theorem barrier_of_end : ∀ β ∈ Ioo (0 : ℝ) 1, ∃ R c : ℝ, AH.R₁ ≤ R ∧ 0 < c ∧ ∀ y, R ≤ AH.r y →
    TauCeti.Manifold.laplaceBeltrami 𝓘₄ (fun z => AH.r z ^ (-β)) y ≤ -c * AH.r y ^ (-β - 2) := by
  exact AHEndAux.barrier_end AH

/-- `vol{r ≤ R} ≤ C R³`: `{r ≤ R₁ + 1}` is compact; the rest is the image of
`{R₁ < |z|² ≤ R}` under the `8`-to-`1` map `endMap`, `√det g_TN = 32(t − 2)`, errors `O(e^{−ct})`. -/
theorem vol_le_of_end : ∃ Cvol : ℝ, ∀ R : ℝ, 1 ≤ R →
    TauCeti.riemannianVolume 𝓘₄ AH.Y {y | AH.r y ≤ R} ≤ ENNReal.ofReal (Cvol * R ^ 3) := by
  exact AHEndAux.vol_le_end AH

/-! ### The generators `ξ_j` and the strictly subharmonic function `|ξ₀|²` -/

/-- The generator `ξ_j(y) = d/ds|₀ rot(rotSO3 j s) y` of the rotations about the `j`-th axis (see (Y3);
exists as a smooth field by `rot_gen_smooth`). With this sign `L_{ξ_j}W_k = ε_{jkl}W_l`. -/
noncomputable def xi (j : Fin 3) (y : AH.Y) : TangentSpace 𝓘₄ y :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘₄ (fun s : ℝ ↦ AH.rot (rotSO3 j s) y) 0 (1 : ℝ)

/-- `∇ξ_j` at `y`, the endomorphism `v ↦ ∇_v ξ_j` (Levi-Civita connection). -/
noncomputable def nablaXi (j : Fin 3) (y : AH.Y) : TangentSpace 𝓘₄ y →L[ℝ] TangentSpace 𝓘₄ y :=
  (CovariantDerivative.leviCivitaConnection 𝓘₄ AH.Y) (xi AH j) y

/-- The squared Hilbert–Schmidt norm `∑_a |B e_a|²` in an orthonormal basis `e`. -/
noncomputable def hsNormSq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis (Fin 4) ℝ V) (B : V →L[ℝ] V) : ℝ :=
  ∑ a, ‖B (e a)‖ ^ 2

/-- `ξ_j` is a smooth vector field (`rot_gen_smooth`: the derivative in `s` of a jointly
smooth map is smooth in `y`). -/
theorem xi_smooth (j : Fin 3) :
    ContMDiff 𝓘₄ (𝓘(ℝ, E4).tangent) ∞ (fun y ↦ (⟨y, xi AH j y⟩ : TangentBundle 𝓘₄ AH.Y)) := by
  exact AHXiAux2.xi_smooth' AH j

/-- `ξ_j` is a Killing field: `∇ξ_j` is skew (`rot_isometry`: differentiate
`g(d rot_s u, d rot_s v) = g(u, v)` at `s = 0`; torsion-free Levi-Civita connection). -/
theorem xi_killing (j : Fin 3) (y : AH.Y) (u v : TangentSpace 𝓘₄ y) :
    @inner ℝ (TangentSpace 𝓘₄ y) _ (nablaXi AH j y u) v +
      @inner ℝ (TangentSpace 𝓘₄ y) _ u (nablaXi AH j y v) = 0 := by
  exact AHXiAux3.gen_skew AH j y u v

/-- `L_{ξ₀}W₁ = W₂` in the form `W₁(∇_uξ₀, v) + W₁(u, ∇_vξ₀) = W₂(u, v)`: differentiate
`W_rot` (`(rot A_s)^*W₁ = ∑_l (A_s)_{1l} W_l`, `d/ds|₀ A_s = E₀`, `(E₀)₁₂ = 1`) and use `∇W₁ = 0`
(`CoreRicciFlatAux4.W_parallel'`, whose proof uses only the `AtiyahHitchinData` of its `CoreY` argument) and
`L_ξW = ∇_ξW + W(∇·ξ, ·) + W(·, ∇·ξ)`. -/
theorem xi0_derivation (y : AH.Y) (u v : TangentSpace 𝓘₄ y) :
    (AH.W 1).val y ![nablaXi AH 0 y u, v] + (AH.W 1).val y ![u, nablaXi AH 0 y v] =
      (AH.W 2).val y ![u, v] := by
  exact AHXiAux4.xi0_core AH y u v

/-- The complex structures are isometries: `|I_i u| = |u|` (from AH2: the `W_i` are
pairwise wedge-orthogonal with `W_i ∧ W_i = 2 vol`, so they span `Λ⁺` orthonormally with `|W_i|² = 2`;
cf. `CoreRicciFlatAux4.quat_facts`). -/
theorem I_isometry (i : Fin 3) (y : AH.Y) (u : TangentSpace 𝓘₄ y) : ‖AH.I i y u‖ = ‖u‖ := by
  exact AHXiAux1.I_isometry' AH i y u

/-- Bochner for the Killing field `ξ_j` on the Ricci-flat `Y`:
`Δ|ξ_j|² = 2|∇ξ_j|²_{HS}` (`½Δ|ξ|² = |∇ξ|² − Ric(ξ,ξ)`, `Ric = 0` by `CoreRicciFlatAux4.ricciFlat'`, whose
proof uses only the package). -/
theorem laplace_xi_normSq (j : Fin 3) (y : AH.Y) (e : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)) :
    TauCeti.Manifold.laplaceBeltrami 𝓘₄
        (fun z ↦ @inner ℝ (TangentSpace 𝓘₄ z) _ (xi AH j z) (xi AH j z)) y =
      2 * hsNormSq e (nablaXi AH j y) := by
  unfold hsNormSq
  exact AHXiAux5.laplace_gen AH j y e

/-- **Lemma (pure linear algebra).** In a 4-dimensional Euclidean space, if `I₁, I₂` are isometries, `B`
is skew and `I₁B − BI₁ = I₂` (written with the inner product), then `|B|²_{HS} ≥ 1`.
Proof: `4 = tr(I₂ᵀI₂) = ⟨I₁ᵀI₂, B⟩ − ⟨I₂I₁ᵀ, B⟩ ≤ 2|I₁ᵀI₂|·|B| = 4|B|` (Frobenius; `|Q|² = 4` for orthogonal `Q`). -/
theorem hsNormSq_ge_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis (Fin 4) ℝ V) (B I₁ I₂ : V →L[ℝ] V)
    (h₁ : ∀ u, ‖I₁ u‖ = ‖u‖) (h₂ : ∀ u, ‖I₂ u‖ = ‖u‖)
    (hB : ∀ u v, @inner ℝ V _ (B u) v + @inner ℝ V _ u (B v) = 0)
    (hd : ∀ u v, @inner ℝ V _ (I₁ (B u)) v + @inner ℝ V _ (I₁ u) (B v) = @inner ℝ V _ (I₂ u) v) :
    1 ≤ hsNormSq e B := by
  unfold hsNormSq
  exact AHXiAux1.hs_ge_one e B I₁ I₂ h₁ h₂ hB hd

/-- `|ξ₀|²` is smooth (`xi_smooth`, smooth metric). -/
theorem xi_normSq_smooth (j : Fin 3) :
    ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ (fun z ↦ @inner ℝ (TangentSpace 𝓘₄ z) _ (xi AH j z) (xi AH j z)) := by
  exact AHXiAux2.gen_normSq_smooth AH j

/-- Each tangent space has an orthonormal basis indexed by `Fin 4`. -/
theorem exists_orthonormalBasis (y : AH.Y) : Nonempty (OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)) := by
  have h : Module.finrank ℝ (TangentSpace 𝓘₄ y) = 4 := by
    exact finrank_euclideanSpace_fin
  exact ⟨(stdOrthonormalBasis ℝ (TangentSpace 𝓘₄ y)).reindex (finCongr h)⟩

/-- **`|ξ₀|²` is strictly subharmonic, `Δ|ξ₀|² ≥ 2`**. -/
theorem exists_strictSubharmonic : ∃ Φ : AH.Y → ℝ, ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ Φ ∧
    ∀ y, 0 < TauCeti.Manifold.laplaceBeltrami 𝓘₄ Φ y := by
  refine ⟨_, xi_normSq_smooth AH 0, fun y => ?_⟩
  obtain ⟨e⟩ := exists_orthonormalBasis AH y
  rw [laplace_xi_normSq AH 0 y e]
  have h := hsNormSq_ge_one e (nablaXi AH 0 y) (AH.I 1 y) (AH.I 2 y) (I_isometry AH 1 y)
    (I_isometry AH 2 y) (xi_killing AH 0 y) (fun u v => by
      have := xi0_derivation AH y u v
      rwa [AH.W_eq_inner, AH.W_eq_inner, AH.W_eq_inner] at this)
  linarith

/-! ### Assembly -/

/-- **`CoreY` from the package**: every field is a consequence of `AtiyahHitchinData` (lemmas above), so `CoreY`
carries no assumption of its own. -/
noncomputable def coreYOfEnd : Existence.CoreY where
  ah := AH
  noncompact := noncompact_of_end AH
  R₀ := max AH.R₁ (curv_le_of_end AH).choose
  R₀_pos := lt_of_lt_of_le (by linarith [AH.two_lt_R₁]) (le_max_left _ _)
  r_smooth := (r_smooth_of_end AH).mono fun y hy =>
    show AH.R₁ < AH.r y from lt_of_le_of_lt (le_max_left _ _) hy
  y₀ := (dist_le_of_end AH).choose
  Cd := (dist_le_of_end AH).choose_spec.choose
  dist_le := (dist_le_of_end AH).choose_spec.choose_spec
  Crm := (curv_le_of_end AH).choose_spec.choose
  curv_le := fun y hy => (curv_le_of_end AH).choose_spec.choose_spec y
    (le_trans (le_max_right _ _) hy)
  barrier := fun β hβ => by
    obtain ⟨R, c, hR, hc, h⟩ := barrier_of_end AH β hβ
    exact ⟨max R (max AH.R₁ (curv_le_of_end AH).choose), c, le_max_right _ _, hc,
      fun y hy => h y (le_trans (le_max_left _ _) hy)⟩
  Cvol := (vol_le_of_end AH).choose
  vol_le := (vol_le_of_end AH).choose_spec
  Φ := (exists_strictSubharmonic AH).choose
  Φ_smooth := (exists_strictSubharmonic AH).choose_spec.1
  Φ_subharmonic := (exists_strictSubharmonic AH).choose_spec.2

end EinsteinSmallDiameter.Construction.AHEndFacts
