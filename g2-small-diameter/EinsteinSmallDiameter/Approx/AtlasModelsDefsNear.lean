import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCtx

/-!
# Definitions for the near-plane and lower-bulk models (M2 `models_near`, M3 `models_bulkLow`)

Everything here is a DEFINITION; the `FlatModel` field obligations are the lemmas of
`AtlasModelsDefsNearFields.lean`, the models themselves are in `AtlasModelsDefsNearModels.lean`.

**The array model** (types (ii)/(iii) of the blow-up models lemma, `n = 6`): at a bulk point `x = bulkMap p₀`, `y₀ = π(p₀)`, scale
`s = ρ(x)`, a *frame* `fr` (family `F`, own-array base labels `(a₀, b₀)` (even), partner meeting point offsets `(a₁, b₁)`
(odd), fibre label `c₀` (even), exponential coordinate `X ∈ ℝ⁶` of `y₀`) gives the point
`o = (0,a₀,b₀,a₀,b₀,0)·(0,a₁,b₁,0,0,c₀) ∈ H` and the MODEL COORDINATES `v ↦ arrPt v = Φ_F(o · exp(X + s v_H))`.
In these coordinates:
* the own array `Φ_F L_γ σ(0,0,c₀+2j)` is EXACTLY the coordinate 3-plane `{v⁴ = −ξ⁴, v⁵ = −ξ⁵, v⁶ = 2jL_T/s − ξ⁶}`
  (`ξ = X/s`), the partner array `Φ_F L_γ σθ₃(a₁,b₁,c₀+2j+1)` EXACTLY `{v² = −ξ², v³ = −ξ³, v⁶ = (2j+1)L_T/s − ξ⁶}`
  (H is 2-step nilpotent: cosets of subgroups are affine in exponential coordinates, and `o` lies over the meeting point
  of the two arrays, so both families of cosets are coordinate planes);
* the deck elements of `Π̂` fixing the base point of `o` (classes `1, g₃, g_σ, g_σg₃`) act EXACTLY by
  `v ↦ G v + b` (`G` the sign matrix), and they are the only elements with isometric induced maps.
  Hence `arrAllowed` (all isometric induced maps, any circle shift) is exactly invariant (`allowed_L`) and every allowed
  map is realised by a deck transformation by definition — no symmetry of `L` that is not induced.
Charts `arrPsi`: as `mdlPsi` of M4, centred at a lift of `arrPt v`, flowing along `afVec F (sqBall(13/10·rad v)(p − v))`;
the squash radius `13/10·rad v` (not `rad v`) keeps the transition domains of (B3′), (B4′), (A4) inside the unsquashed ball,
and the reach `1.84 rad v < dist(v, L)` keeps the flows `≥ 0.08·
dist(v, L)` away from `L`.

**The trivial model** (M2 for thresholds `t ≥ nearT0`, where `η t` may be large): one plane `{v⁴ = 1, v⁵ = 0}`, no
collapsed directions, allowed maps = the identity; charts = the atlas chart at `x` composed with the dilation by `λ`
(`trivPsi`), so (B3′), (A8) follow from the raw-chart transition lemma.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-! ### Coordinate 3-planes and collapsed directions -/

/-- The affine subspace `{p | pⁱ = a ∧ pʲ = b ∧ pᵏ = c}` of `ℝ⁷` (codimension 3 for distinct `i, j, k`). -/
noncomputable def cylPlane3 (i j k : Fin 7) (a b c : ℝ) : AffineSubspace ℝ E7 where
  carrier := {p | E7.coord i p = a ∧ E7.coord j p = b ∧ E7.coord k p = c}
  smul_vsub_vadd_mem' := by
    intro r p1 p2 p3 h1 h2 h3
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, smul_eq_mul] at *
    exact ⟨by rw [h1.1, h2.1, h3.1]; ring, by rw [h1.2.1, h2.2.1, h3.2.1]; ring,
      by rw [h1.2.2, h2.2.2, h3.2.2]; ring⟩

/-- The circle direction `e₀` (kernel of the coordinates `1..6`): the collapsed direction of the array models. -/
noncomputable def circV : Submodule ℝ E7 :=
  LinearMap.ker (E7.coord 1).toLinearMap ⊓ LinearMap.ker (E7.coord 2).toLinearMap ⊓
    LinearMap.ker (E7.coord 3).toLinearMap ⊓ LinearMap.ker (E7.coord 4).toLinearMap ⊓
    LinearMap.ker (E7.coord 5).toLinearMap ⊓ LinearMap.ker (E7.coord 6).toLinearMap

/-! ### Frames and model coordinates of the array model -/

/-- The coframe action of `A_F` (the affine transport lemma), on chart vectors `(v⁰, v¹..v⁶)` (circle unchanged):
`σ`: identity; `σθ₃`: `(v¹, v⁴, v⁵, −v², −v³, v⁶)`; `σθ₁`: `(v⁶, v⁴, −v³, −v², −v⁵, −v¹)`; `σθ₂`: `(v⁶, v², v⁵, v⁴, −v³, −v¹)`.
`Φ_F(y · exp w) = Φ_F(y) · exp(afVec F w)` when `L₂ = L₃`. -/
noncomputable def afVec (F : Fam) (v : E7) : E7 :=
  match F with
  | Fam.F0 => v
  | Fam.F3 => E7.ofFun ![E7.coord 0 v, E7.coord 1 v, E7.coord 4 v, E7.coord 5 v, -E7.coord 2 v, -E7.coord 3 v,
      E7.coord 6 v]
  | Fam.F1 => E7.ofFun ![E7.coord 0 v, E7.coord 6 v, E7.coord 4 v, -E7.coord 3 v, -E7.coord 2 v, -E7.coord 5 v,
      -E7.coord 1 v]
  | Fam.F2 => E7.ofFun ![E7.coord 0 v, E7.coord 6 v, E7.coord 2 v, E7.coord 5 v, E7.coord 4 v, -E7.coord 3 v,
      -E7.coord 1 v]

/-- **A frame of the array model**: family `F`, own-array base labels `(a₀, b₀)`, partner meeting-point offsets
`(a₁, b₁)`, fibre label `c₀`, and the exponential coordinate `X` (coframe units) of the point. -/
structure ArrFrame where
  F : Fam
  a₀ : ℤ
  b₀ : ℤ
  a₁ : ℤ
  b₁ : ℤ
  c₀ : ℤ
  X : E6

/-- The origin `o = (0,a₀,b₀,a₀,b₀,0) · (0,a₁,b₁,0,0,c₀)` of the exponential coordinates (σ-normalised; the first factor
is a lattice element of `Γ` moving the array `σ(0,0,·)` to `σ(a₀,b₀,·)`, the second lies on `σ(0,0,c₀)` over the meeting
point `(a₁, b₁)` with the partner array `σθ₃(a₁,b₁,·)`). -/
def ArrFrame.o (fr : ArrFrame) : H :=
  (⟨0, fr.a₀, fr.b₀, fr.a₀, fr.b₀, 0⟩ : H) * ⟨0, fr.a₁, fr.b₁, 0, 0, fr.c₀⟩

/-- **The model coordinates** `v ↦ Φ_F(o · exp(X + s v_H))` (the circle coordinate `v⁰` is not seen in `H`). -/
noncomputable def arrPt (P : Params) (fr : ArrFrame) (s : ℝ) (v : E7) : H :=
  Nil.Phi fr.F (hExpAt P fr.o (fr.X + s • v16 v))

/-- The position `ξ = X/s` of the point in model coordinates relative to `o` (circle component `0`). -/
noncomputable def arrXi (fr : ArrFrame) (s : ℝ) : E7 := E7.ofFun (Fin.cons 0 (fun a : Fin 6 => fr.X a / s))

/-- The own-array plane `j`: `{v⁴ = −ξ⁴, v⁵ = −ξ⁵, v⁶ = 2jL_T/s − ξ⁶}`. -/
noncomputable def arrOwn (P : Params) (fr : ArrFrame) (s : ℝ) (j : ℤ) : AffineSubspace ℝ E7 :=
  cylPlane3 4 5 6 (-E7.coord 4 (arrXi fr s)) (-E7.coord 5 (arrXi fr s))
    (2 * j * P.LT / s - E7.coord 6 (arrXi fr s))

/-- The partner-array plane `j`: `{v² = −ξ², v³ = −ξ³, v⁶ = (2j+1)L_T/s − ξ⁶}`. -/
noncomputable def arrPar (P : Params) (fr : ArrFrame) (s : ℝ) (j : ℤ) : AffineSubspace ℝ E7 :=
  cylPlane3 2 3 6 (-E7.coord 2 (arrXi fr s)) (-E7.coord 3 (arrXi fr s))
    ((2 * j + 1) * P.LT / s - E7.coord 6 (arrXi fr s))

/-- The deleted set of the array model: the FULL own array and the FULL partner array (no truncation: truncated windows
are not invariant under the reflections). -/
noncomputable def arrL (P : Params) (fr : ArrFrame) (s : ℝ) : Set (AffineSubspace ℝ E7) :=
  Set.range (arrOwn P fr s) ∪ Set.range (arrPar P fr s)

/-- Local finiteness constant: a unit ball meets at most `⌈s/L_T⌉ + 1` planes of each array (spacing `2L_T/s`). -/
noncomputable def arrN₀ (P : Params) (s : ℝ) : ℕ := 2 * (⌈s / P.LT⌉₊ + 1)

/-- **Allowed maps of the array model**: the affine maps `g` with a sign-matrix linear part that are INDUCED by a deck
element `h ∈ Π̂` in the model coordinates, `h ∘ arrPt = arrPt ∘ g` (circle part of `g.b` free). Exactly the deck
elements fixing the base point of `o` qualify. -/
def arrAllowed (P : Params) (fr : ArrFrame) (s : ℝ) : Set AllowedMap :=
  {g | (∃ k : Fin 8, g.A = signIso (sgnV k)) ∧
    ∃ h ∈ Nil.Pihat, ∀ v : E7, h (arrPt P fr s v) = arrPt P fr s (g.toFun v)}

/-- **The frame conditions at `y₀`, scale `s`**: parities, `arrPt 0 = y₀`, `o` over the NEAREST meeting point
(`|X²| ≤ L₂`, `|X³| ≤ L₃`), and the own array contains a plane realising `r(y₀)` (labels `(a₀, b₀, c₀)` of
`PlaneIdx`, family `F`). Existence: lemma `arr_frame`. -/
def ArrFrameAt (P : Params) (y₀ : H) (fr : ArrFrame) : Prop :=
  Even fr.a₀ ∧ Even fr.b₀ ∧ Odd fr.a₁ ∧ Odd fr.b₁ ∧ Even fr.c₀ ∧
    Nil.Phi fr.F (hExpAt P fr.o fr.X) = y₀ ∧ |fr.X 1| ≤ P.L2 ∧ |fr.X 2| ≤ P.L3 ∧
    ∃ q : PlaneIdx, q.F = fr.F ∧ q.a = fr.a₀ ∧ q.b = fr.b₀ ∧ q.c = fr.c₀ ∧
      rPlane P.L2 P.L3 P.LT q y₀ = rmin P.L2 P.L3 P.LT y₀

/-! ### Charts of the array model -/

open Classical in
/-- Centre of the array chart at `v`: `p₀` for `v = 0`, else `rot(s v⁰/g_s)` of a lift of `arrPt v`. -/
noncomputable def arrCentre (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) (s : ℝ) (v : E7) :
    BulkCover I.D :=
  if v = 0 then p₀ else rotB I (s * E7.coord 0 v / I.P.gs) (bulkLift I p₀ (arrPt I.P fr s v))

open Classical in
/-- **The array chart family**: for admissible `v`,
`Ψ_v p = bulkMap(bulkChartUp(c_v, s, afVec F (sqBall(13/10 · rad v)(p − v))))`; constant `bulkMap p₀` otherwise. -/
noncomputable def arrPsi (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) (s : ℝ) (m : FlatModel)
    (R : ℝ) (v p : E7) : I.sevenManifold.M :=
  if v ∈ m.Adm R then
    bulkMap I (bulkChartUp I (arrCentre I p₀ fr s v) s (afVec fr.F (sqBall (13 / 10 * m.rad v) (p - v))))
  else bulkMap I p₀

/-! ### Thresholds and the trivial model -/

/-- **Threshold of M2**: `nearT0 R₁ = (100 R₁)^{-4/3}`, `R₁` the constant of the bulk-cover radius `R = R₁ g_s`
(`FamilyScales.R_eq`). For `t < nearT0` the array charts of size `≤ S(t)` stay at true distance `≥ 4R₁g_s` from the planes at
points with `κ = g_s/ρ < t` (`50 R₁ S(t) ≤ 1/t`); for `t ≥ nearT0` M2 uses the trivial model with a
large `η t`. -/
noncomputable def nearT0 (R₁ : ℝ) : ℝ := (100 * R₁)⁻¹ ^ (4 / 3 : ℝ)

/-- The deleted set of the trivial model: the plane `{v⁴ = 1, v⁵ = 0}` (distance `1` from `0`). -/
noncomputable def trivQ : AffineSubspace ℝ E7 := cylPlane 4 5 1 0

/-- Allowed maps of the trivial model: the identity only. -/
def trivMaps : Set AllowedMap := {g | g.A = LinearIsometryEquiv.refl ℝ E7 ∧ g.b = 0}

/-- Dilation factor of the trivial charts for model sizes `≤ Smax`: `λ = c₀/(4(Smax + 3))`, so chart points
`‖p‖ ≤ Smax + 2` stay in `B(0, c₀/4)`. -/
noncomputable def trivLam (c₀ Smax : ℝ) : ℝ := c₀ / (4 * (Smax + 3))

/-- **The trivial charts**: every `Ψ_v` is the atlas chart at `x` composed with the dilation by `λ`. -/
noncomputable def trivPsi {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α) (x : D.M) (lam : ℝ) :
    E7 → E7 → D.M :=
  fun _ p => A.chart x (lam • p)

end Approx
end EinsteinSmallDiameter
