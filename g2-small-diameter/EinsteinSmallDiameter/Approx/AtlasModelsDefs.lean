import EinsteinSmallDiameter.Approx.AtlasModelsLeavesDefs
import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux1

/-!
# Definitions for the regional models lemmas: flat model charts, base planes, induced maps

Everything here is a definition. The proof obligations of the structure fields of the concrete flat models are
the lemmas of `AtlasModelsDefsFields.lean`; the models themselves (`mdlV`, `mdlIV`) are in `AtlasModelsDefsModels.lean`.

* `hExpAt P y w` — the point `y · exp(w^a E_a)` of `H` (coframe offset `w ∈ ℝ⁶`), the closed form `abxCFt` of the
  horizontal flow's base curve (`AtlasBulkFlowAux1.abx_hFlow_base_cf`).
* `bulkLift`, `mdlCentre`, `mdlPsi` — the flat model charts: the centre `c_v` is A lift
  of `π(p₀) · exp(s v_H)` rotated by `s v⁰/g_s` (`p₀` itself for `v = 0`, so that (B2′) holds exactly; NOT the flow from `p₀`
  along `v`, whose base segment may cross the planes), and `Ψ_v p = bulkMap(bulkChartUp(c_v, s, sqBall(rad v)(p − v)))`
  for admissible `v`, constant `bulkMap p₀` otherwise (the smoothness clause is for EVERY `v`).
* `cylPlane i j a b = {p | pⁱ = a, pʲ = b}` (a base two-plane times the fibre and circle directions, codimension 2).
* `bplane P y s f m n` — the rescaled base projection, in the model coordinates at `y` and scale `s`, of the plane array
  `(f, m, n)` (the lemma on the planes; families `σ, σθ₃, σθ₁, σθ₂` = `f = 0, 1, 2, 3`); `mdlLall` — all of them.
* `inducedMaps P y s` — the affine maps `v ↦ A_k v + b` induced on the model coordinates by `Π̂` (the lemma on the groups `Π ⊂ Π̂`, (c)):
  linear part one of the eight sign matrices `signVecs`, base part of `b` determined by the class `k` and the lattice element
  `γ`, fibre and circle parts of `b` free (central lattice and circle, realised up to the meshes `L_T/s`, `2πg_s/s`).
* `fibreV` — the collapsed directions `0, 1, 6` (circle and fibre) of types (iv), (v).
* `mdlLcl P y s W` — the cluster of base planes meeting `closedBall 0 W` (coarse type (iv) models).
* Regime functions of `models_bulkHigh`: `hiW`, `hiC1`, `hiDc`; family sequences `hiErr`, `hiRX`; point data `hiS`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-! ### Charts -/

/-- The point `y · exp(w^a E_a)` of `H` for a coframe offset `w` (closed form of the base curve of the horizontal flow,
`abxCFt`; `toE6` = coordinates `y¹..y⁶`). -/
noncomputable def hExpAt (P : Params) (y : H) (w : E6) : H := toE6.symm (abxCFt P w (toE6 y) 1)

open Classical in
/-- A lift of `y ∈ H` to the bulk cover if there is one (else the junk point `d`). -/
noncomputable def bulkLift (I : ConstructionInput) (d : BulkCover I.D) (y : H) : BulkCover I.D :=
  if h : ∃ c : BulkCover I.D, bulkProj I.D c = y then h.choose else d

open Classical in
/-- **Centre of the model chart at `v`** (scale `s`, reference lift `p₀` of the point `x`): `p₀` for `v = 0`, otherwise
`rot(s v⁰/g_s)` of a lift of `π(p₀) · exp(s v_H)`. -/
noncomputable def mdlCentre (I : ConstructionInput) (p₀ : BulkCover I.D) (s : ℝ) (v : E7) : BulkCover I.D :=
  if v = 0 then p₀ else
    rotB I (s * E7.coord 0 v / I.P.gs) (bulkLift I p₀ (hExpAt I.P (bulkProj I.D p₀) (s • v16 v)))

open Classical in
/-- **The flat model chart family** for admissible `v`,
`Ψ_v p = bulkMap(bulkChartUp(c_v, s, sqBall(rad v)(p − v)))` (radial gauge around `c_v`; `sqBall(rad v)` is the identity on
`closedBall 0 (rad v)` and keeps the horizontal flow within `√2 rad v < dist(v, L)`); constant `bulkMap p₀` otherwise. -/
noncomputable def mdlPsi (I : ConstructionInput) (p₀ : BulkCover I.D) (s : ℝ) (m : FlatModel) (R : ℝ) (v p : E7) :
    I.sevenManifold.M :=
  if v ∈ m.Adm R then bulkMap I (bulkChartUp I (mdlCentre I p₀ s v) s (sqBall (m.rad v) (p - v)))
  else bulkMap I p₀

/-! ### Base planes -/

/-- The affine subspace `{p | pⁱ = a ∧ pʲ = b}` of `ℝ⁷` (for `i ≠ j` of codimension 2). -/
noncomputable def cylPlane (i j : Fin 7) (a b : ℝ) : AffineSubspace ℝ E7 where
  carrier := {p | E7.coord i p = a ∧ E7.coord j p = b}
  smul_vsub_vadd_mem' := by
    intro c p1 p2 p3 h1 h2 h3
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, smul_eq_mul] at *
    exact ⟨by rw [h1.1, h2.1, h3.1]; ring, by rw [h1.2, h2.2, h3.2]; ring⟩

/-- The two normal coordinates of the base planes of family `f` (`σ: 4,5`; `σθ₃: 2,3`; `σθ₁: 2,5`; `σθ₂: 3,4`;
the lemma on the planes, labels transported by `Φ_F`; Lean `Construction.Xpl_fst`, `Xpl_snd`). -/
def famIJ : Fin 4 → Fin 7 × Fin 7 := ![(4, 5), (2, 3), (2, 5), (3, 4)]

/-- The values of the two normal coordinates (in `y`-units) of the base plane `(f, m, n)`:
`σ: (2m, 2n)`, `σθ₃: (2m+1, 2n+1)`, `σθ₁: (2m, 2n+1)`, `σθ₂: (2m, 2n+1)`. -/
def famOff (f : Fin 4) (m n : ℤ) : ℝ × ℝ :=
  (![fun m n : ℤ => ((2 * m : ℝ), (2 * n : ℝ)), fun m n : ℤ => ((2 * m + 1 : ℝ), (2 * n + 1 : ℝ)),
    fun m n : ℤ => ((2 * m : ℝ), (2 * n + 1 : ℝ)), fun m n : ℤ => ((2 * m : ℝ), (2 * n + 1 : ℝ))] : Fin 4 → ℤ → ℤ → ℝ × ℝ)
    f m n

/-- The length scale of the coframe direction `i` of the base: `L₂` for `2, 4`, `L₃` for `3, 5` (junk elsewhere). -/
noncomputable def coordL (P : Params) (i : Fin 7) : ℝ := if i = 2 ∨ i = 4 then P.L2 else P.L3

/-- The coordinate `yⁱ` of `y ∈ H` (`i = 1..6`; `0` for `i = 0`). -/
def hY (y : H) (i : Fin 7) : ℝ := ![0, y.y1, y.y2, y.y3, y.y4, y.y5, y.y6] i

/-- **The base plane `(f, m, n)` in the model coordinates at `y`, scale `s`**: `{v | vⁱ = (Lᵢ offᵢ − Lᵢ yⁱ)/s, vʲ = …}`
(base coordinates of `y · exp(s v)` are `Lᵢ yⁱ + s vⁱ` exactly: the base of `H` is abelian). -/
noncomputable def bplane (P : Params) (y : H) (s : ℝ) (f : Fin 4) (m n : ℤ) : AffineSubspace ℝ E7 :=
  cylPlane (famIJ f).1 (famIJ f).2
    ((coordL P (famIJ f).1 * (famOff f m n).1 - coordL P (famIJ f).1 * hY y (famIJ f).1) / s)
    ((coordL P (famIJ f).2 * (famOff f m n).2 - coordL P (famIJ f).2 * hY y (famIJ f).2) / s)

/-- All rescaled base planes (the deleted set of type (v)). -/
noncomputable def mdlLall (P : Params) (y : H) (s : ℝ) : Set (AffineSubspace ℝ E7) :=
  Set.range fun q : Fin 4 × ℤ × ℤ => bplane P y s q.1 q.2.1 q.2.2

/-- The cluster of base planes meeting `closedBall 0 W` (the deleted set of the coarse type (iv) models). -/
noncomputable def mdlLcl (P : Params) (y : H) (s W : ℝ) : Set (AffineSubspace ℝ E7) :=
  {Q ∈ mdlLall P y s | ((Q : Set E7) ∩ closedBall 0 W).Nonempty}

/-- The collapsed directions `0, 1, 6` (circle, fibre): the kernel of the four base coordinates. -/
noncomputable def fibreV : Submodule ℝ E7 :=
  LinearMap.ker (E7.coord 2).toLinearMap ⊓ LinearMap.ker (E7.coord 3).toLinearMap ⊓
    LinearMap.ker (E7.coord 4).toLinearMap ⊓ LinearMap.ker (E7.coord 5).toLinearMap

/-! ### Induced maps -/

/-- The base coordinate indices `2, 3, 4, 5`. -/
def bIdx : Fin 4 → Fin 7 := ![2, 3, 4, 5]

/-- The sign vector of class `k` (`signVecs`, true = `-1`; order: `1, g₃, g₂, g₁, g_σ, g_σg₃, g_σg₂, g_σg₁`, as in
the lemma on the groups `Π ⊂ Π̂`, (c)). -/
def sgnV (k : Fin 8) : Fin 7 → Bool := signVecs.getD k (fun _ => false)

/-- The sign `±1` of class `k` on the coordinate `i`. -/
def sgnR (k : Fin 8) (i : Fin 7) : ℝ := if sgnV k i then -1 else 1

/-- The base translation `s_k` (in `y`-units, coordinates `2..5`) of class `k`: `0, s₃, s₂, s₁, 0, s₃, s₂, s₁` with
`s₁ = (0,2,0,0)`, `s₂ = (2,0,0,0)`, `s₃ = (−2,2,0,0)` (the lemma on the groups `Π ⊂ Π̂`, (c)). -/
def sK : Fin 8 → Fin 4 → ℤ :=
  ![![0, 0, 0, 0], ![-2, 2, 0, 0], ![2, 0, 0, 0], ![0, 2, 0, 0],
    ![0, 0, 0, 0], ![-2, 2, 0, 0], ![2, 0, 0, 0], ![0, 2, 0, 0]]

/-- **The maps induced by `Π̂` on the model coordinates at `y`, scale `s`**: `v ↦ A_k v + b` with `A_k` the sign isometry
of class `k`, and base part `bⁱ = (εᵢ Lᵢyⁱ − Lᵢyⁱ + Lᵢ(2γᵢ + s_{k,i}))/s` for a lattice vector `2γ` (`γ₀ − γ₂`, `γ₁ − γ₃`
even: the definition of `Γ`); fibre and circle parts of `b` arbitrary. -/
noncomputable def inducedMaps (P : Params) (y : H) (s : ℝ) : Set AllowedMap :=
  {g | ∃ (k : Fin 8) (γ : Fin 4 → ℤ), Even (γ 0 - γ 2) ∧ Even (γ 1 - γ 3) ∧ g.A = signIso (sgnV k) ∧
    ∀ i : Fin 4, E7.coord (bIdx i) g.b =
      (sgnR k (bIdx i) * (coordL P (bIdx i) * hY y (bIdx i)) - coordL P (bIdx i) * hY y (bIdx i) +
        coordL P (bIdx i) * (2 * γ i + sK k i)) / s}

/-- The induced maps preserving the cluster `mdlLcl P y s W` (allowed maps of the coarse model). -/
noncomputable def clusterMaps (P : Params) (y : H) (s W : ℝ) : Set AllowedMap :=
  {g ∈ inducedMaps P y s |
    g.toFun '' (⋃ Q ∈ mdlLcl P y s W, (Q : Set E7)) = ⋃ Q ∈ mdlLcl P y s W, (Q : Set E7)}

/-- Scale conditions under which the concrete flat models are defined: `0 < s ≤ L_b`, `L₂ = L₃`. -/
structure MdlScale (P : Params) (s : ℝ) : Prop where
  pos : 0 < s
  le : s ≤ Scales.Lb P
  L23 : P.L2 = P.L3

/-! ### Regimes and sequences of `models_bulkHigh` -/

/-- Window radius of the coarse models at threshold `t`: `2 S(t) + 4` (chart points have `‖p‖ ≤ S(t) + 1`; their nearest
plane is within `2‖p‖ + 1` of `0`). -/
noncomputable def hiW (t : ℝ) : ℝ := 2 * modelS t + 4

/-- Threshold of `c = s/L_b` between coarse (`c < hiC1 t`) and capped good (`c ≥ hiC1 t`) models: `1/(4 hiW t + 1)`
(disjoint base planes are `≥ L_b/s = 1/c` apart, so for `1/c > 4W` the cluster is a single plane or a meeting pair). -/
noncomputable def hiC1 (t : ℝ) : ℝ := 1 / (4 * hiW t + 1)

/-- Parameter bound of capped good models: `16 (4 hiW t + 1) ≥ 16/hiC1 t` (cap `L_b/s`, `dist(·, L) ≤ √2 L_b/s`,
representatives `‖b‖ ≤ 4 L_b/s`). -/
noncomputable def hiDc (t : ℝ) : ℝ := 16 * (4 * hiW t + 1)

/-- `L_T/L_b` of member `k`. -/
noncomputable def famRatio (Sf : SolFamily Is) (k : ℕ) : ℝ := (Is (k + Sf.N₀)).P.LT / Scales.Lb (Is (k + Sf.N₀)).P

/-- Error scale of the upper-bulk models: `(L_T/L_b)^{1/4}` (dominates `L_T/s ≤ (L_T/L_b)^{1/2}`, `m̃ s R² ≲ (L_T/L_b)R²`,
`g_s/s`, `ε log(1/ε)` for `R ≤ hiRX`). -/
noncomputable def hiErr (Sf : SolFamily Is) (k : ℕ) : ℝ := famRatio Sf k ^ (1 / 4 : ℝ)

/-- Size bound of the upper-bulk models: `(L_b/L_T)^{1/16}`. -/
noncomputable def hiRX (Sf : SolFamily Is) (k : ℕ) : ℝ := (famRatio Sf k)⁻¹ ^ (1 / 16 : ℝ)

/-- The scale `s = ρ(x)` at the point `x = bulkMap p₀` of member `k`. -/
noncomputable def hiS (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D) : ℝ :=
  (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀)

end Approx
end EinsteinSmallDiameter
