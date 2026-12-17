import EinsteinSmallDiameter.Construction.AtiyahHitchinXiAux2
import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
import TauCeti.Geometry.Manifold.Riemannian.VariationField
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Smooth

open Bundle CovariantDerivative Filter Set TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace EinsteinSmallDiameter.Construction.AHXiAux3
open EinsteinSmallDiameter.Construction AHEndModel AHXiAux2

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (AH : AtiyahHitchinData) (j : Fin 3)

/-- The variation `(s, q) ↦ rot_s (γ q)`. -/
noncomputable def Fv (γ : ℝ → AH.Y) (s q : ℝ) : AH.Y := AH.rot (rotSO3 j s) (γ q)

theorem Fv_smooth (γ : ℝ → AH.Y) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘₄ 2 γ 0) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘₄ 2 (fun z : ℝ × ℝ ↦ Fv AH j γ z.1 z.2) (0, 0) := by
  have hfst : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 2 (Prod.fst : ℝ × ℝ → ℝ) (0, 0) :=
    (contMDiff_iff_contDiff.mpr (by fun_prop : ContDiff ℝ 2 (Prod.fst : ℝ × ℝ → ℝ))).contMDiffAt
  have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 2 (Prod.snd : ℝ × ℝ → ℝ) (0, 0) :=
    (contMDiff_iff_contDiff.mpr (by fun_prop : ContDiff ℝ 2 (Prod.snd : ℝ × ℝ → ℝ))).contMDiffAt
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘₄) 2 (fun z : ℝ × ℝ ↦ (z.1, γ z.2)) (0, 0) :=
    hfst.prodMk (hγ.comp (f := Prod.snd) (g := γ) (0, 0) hsnd)
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ 2 (fun p : ℝ × AH.Y ↦ AH.rot (rotSO3 j p.1) p.2)
      ((fun z : ℝ × ℝ ↦ (z.1, γ z.2)) (0, 0)) :=
    ((AH.rot_gen_smooth j).of_le (by simp)) _
  have h3 := ContMDiffAt.comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘₄) (I'' := 𝓘₄)
    (g := fun p : ℝ × AH.Y ↦ AH.rot (rotSO3 j p.1) p.2) (f := fun z : ℝ × ℝ ↦ (z.1, γ z.2)) (0, 0) h2 h1
  exact h3

theorem Fv_zero (γ : ℝ → AH.Y) : Fv AH j γ 0 = γ := by
  funext q
  show AH.rot (rotSO3 j 0) (γ q) = γ q
  rw [rotSO3_zero, AH.rot_one]

theorem curveVel_Fv (γ : ℝ → AH.Y) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘₄ 2 γ 0) (s : ℝ) :
    curveVelocity 𝓘₄ (Fv AH j γ s) 0 =
      mfderiv 𝓘₄ 𝓘₄ (AH.rot (rotSO3 j s)) (γ 0) (curveVelocity 𝓘₄ γ 0) := by
  have h := curveVelocityWithin_map (I := 𝓘₄) (J := 𝓘₄) (γ := γ) (s := Set.univ) (t := 0)
    (f := AH.rot (rotSO3 j s))
    (((AH.rot_smooth _) (γ 0)).mdifferentiableAt (by simp)) uniqueDiffWithinAt_univ
    ((hγ.mdifferentiableAt (by norm_num)).mdifferentiableWithinAt)
  rw [curveVelocityWithin_univ, curveVelocityWithin_univ] at h
  exact h

/-- Key: at `p = γ 0` with velocity `u`, `⟪∇_u ξ_j, u⟫ = 0`. -/
theorem diag_killing (γ : ℝ → AH.Y) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘₄ 2 γ 0)
    (u : TangentSpace 𝓘₄ (γ 0)) (hvel : curveVelocity 𝓘₄ γ 0 = u) :
    inner ℝ (leviCivitaConnection 𝓘₄ AH.Y (gen AH j) (γ 0) u) u = 0 := by
  have hF := Fv_smooth AH j γ hγ
  have hd := hasDerivAt_norm_sq_curveVelocity (F := Fv AH j γ) (t := 0) hF
  have hconst : (fun s : ℝ ↦ ‖curveVelocity 𝓘₄ (Fv AH j γ s) 0‖ ^ 2) = fun _ ↦ ‖u‖ ^ 2 := by
    funext s
    rw [curveVel_Fv AH j γ hγ s, hvel]
    have := Isometry.norm_mfderiv (I := 𝓘₄) (J := 𝓘₄) (AH.rot_isometry (rotSO3 j s)) (γ 0) u
    exact congrArg (fun x => x ^ 2) this
  rw [hconst] at hd
  have h0 := hd.unique (hasDerivAt_const (0:ℝ) (‖u‖ ^ 2))
  have main : ∀ (G : ℝ → AH.Y) (_ : G = γ) (V : ∀ q, TangentSpace 𝓘₄ (G q))
      (_ : ∀ q, V q = gen AH j (γ q))
      (_ : 2 * inner ℝ ((leviCivitaConnection 𝓘₄ AH.Y).alongCurve G V 0)
        (curveVelocity 𝓘₄ G 0) = 0),
      inner ℝ (leviCivitaConnection 𝓘₄ AH.Y (gen AH j) (γ 0) u) u = 0 := by
    intro G hG V hV h
    subst hG
    have hV' : V = fun q => gen AH j (G q) := funext hV
    subst hV'
    have hh := hasMFDerivAt_curveVelocity (I := 𝓘₄) (hγ.mdifferentiableAt (by norm_num))
    rw [hvel] at hh
    rw [alongCurve_pullback (leviCivitaConnection 𝓘₄ AH.Y) G (gen AH j) hh
      ((xi_smooth' AH j).mdifferentiableAt (by simp) (x := G 0)), hvel] at h
    linarith
  refine main (Fv AH j γ 0) (Fv_zero AH j γ) (variationField 𝓘₄ (Fv AH j γ)) ?_ h0
  intro q
  show curveVelocity 𝓘₄ (fun s => Fv AH j γ s q) 0 = gen AH j (γ q)
  simp only [curveVelocity, curveVelocityWithin, gen, Fv, mfderivWithin_univ]
  rfl

/-- `⟪∇_u ξ_j, u⟫ = 0` at every point. -/
theorem diag_killing_at (p : AH.Y) (u : TangentSpace 𝓘₄ p) :
    inner ℝ (leviCivitaConnection 𝓘₄ AH.Y (gen AH j) p u) u = 0 := by
  let γ : ℝ → AH.Y := fun q ↦ riemannianExp 𝓘₄ AH.Y p (q • u)
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘₄ 2 γ 0 :=
    (contMDiffAt_riemannianExp_smul_zero (I := 𝓘₄) p u).of_le (by simp)
  have key : ∀ (q : AH.Y) (_ : γ 0 = q) (u : TangentSpace 𝓘₄ q), curveVelocity 𝓘₄ γ 0 = u →
      inner ℝ (leviCivitaConnection 𝓘₄ AH.Y (gen AH j) q u) u = 0 := by
    intro q hq
    subst hq
    intro u hu
    exact diag_killing AH j γ hγ u hu
  exact key p (by simp [γ]) u (curveVelocity_riemannianExp_smul_zero (I := 𝓘₄) p u)

/-- `∇ξ_j` is skew: the Killing equation. -/
theorem gen_skew (p : AH.Y) (u v : TangentSpace 𝓘₄ p) :
    inner ℝ (leviCivitaConnection 𝓘₄ AH.Y (gen AH j) p u) v +
      inner ℝ u (leviCivitaConnection 𝓘₄ AH.Y (gen AH j) p v) = 0 := by
  have hK : IsKillingField 𝓘₄ (gen AH j) :=
    ((isMetricCompatible_leviCivitaConnection (M := AH.Y) 𝓘₄).isKillingField_iff_inner_self
      (torsion_leviCivitaConnection_eq_zero (M := AH.Y) 𝓘₄)).2
      ⟨xi_smooth' AH j, diag_killing_at AH j⟩
  have := hK.inner_covariantDerivative_eq_neg (isMetricCompatible_leviCivitaConnection (M := AH.Y) 𝓘₄)
    (torsion_leviCivitaConnection_eq_zero (M := AH.Y) 𝓘₄) p u v
  linarith

end EinsteinSmallDiameter.Construction.AHXiAux3
