import SofaProof.Obtuse.PatternI.S2088Defs
import SofaProof.Acute.Defect

/-!
# Definitions for Corollary 20.7.6(a) (Sections 20.2–20.7)

These are the objects of Sections 20.2–20.7 that the named steps in `C2076Props.lean` are stated
with.

## Polygon caps and the first variation (Section 20.2.1)

* `meshO θ n = Θ_n = {jδ : 1 ≤ j < n}` with `δ = θ/n`, and
  `diamondO θ n = Θ⋄_n = α(Θ_n) ∪ β(Θ_n) ∪ {π/2}`.
* `IsPolyCapO θ n K`: `K` is a polygon cap, a cap of the form `K = P ∩ ⋂_{ψ ∈ Θ⋄_n} H_K(ψ)`.
* `nicheN θ n K = N_n(K) = ⋃_{t ∈ Θ_n} W_K(t)` and `areaN θ n K = A_n(K) = |K ∖ N_n(K)|`.
* `raiseO θ n K ψ₀ η = C⁺_η`: the polygon obtained by raising the supporting line with normal
  `ψ₀` by `η` and leaving every other constraint fixed.
* `FirstVar204 θ n ε K`: the first-variation bound (20.4),
  `limsup_{η↓0} (A_n(C⁺_η) − A_n(K))/η ≤ εδ` at every floating normal.
* `AppSeq2023 θ K`: the hypotheses of Theorem 20.2.3. These are polygon caps `K_i → K` on
  refining dyadic meshes with `A_{n_i}(K_i) ≥ µ*_I` and (20.4) with `ε_i → 0`.

## Exposed length (Section 20.2.2)

* `normPre K V = ⋃_{ψ ∈ V} e_K(ψ)`: the part of `∂K` with an outer normal in `V`.
* `expLen θ K V = H¹(normPre K V ∖ cl N(K))`: the exposed measure `σ_{K,exp}(V)`.
* `expLenN θ n K V = H¹(normPre K V ∖ cl N_n(K))`: the same for a polygon on a mesh.
* `ExpLaw θ K`: the conclusion of Theorem 20.2.3(b) (the refined law on the exposed set), in
  interval form. This bound, with bounded densities satisfying the pointwise bounds a.e., is what
  the later sections use.

## The contact sets (Section 20.4)

* `GammaK θ K = Γ_K`, the part of `∂K` with normals in `α([0, θ)) ∪ β((0, θ])`.
* `GammaO θ K = Γ°_K`, the same without the two end normals `α(0)`, `β(θ)`.
* `RefinedLawOn θ K s`, `Eq206On θ K s`: the refined law and (20.6) a.e. on `s`. On `[0, θ]`
  these are `RefinedLaw θ K` and `Eq206 θ K` of `S2088Defs.lean`.
* `Sec208Open θ K`: the conclusions of Theorem 20.4.2(a) on the open interval `(0, θ)`.

## Floor and top (Sections 20.5, 20.7)

* `floorL K`, `floorR K`: the abscissae of `V_L`, `V_R`, the ends of `K ∩ {z₂ = 0}`;
  `floorLen K = ℓ_bot`. Similarly `topL K`, `topR K`, `topLen K = ℓ_top` for `{z₂ = 1}`.
* `sliceL K y`, `sliceR K y`: the ends `L(y) ≤ R(y)` of the slice `K ∩ {z₂ = y}`.
* `Qfl θ = Q(C)` of Proposition 20.5.2.

## Section 20.6

* `Aval θ K z w = A_z(w)` and `Bval K z w = B_z(w)`: the signed distances from the inner walls,
  with `cl W(w) = {A_z(w) ≤ 0, B_z(w) ≤ 0}` (Lemma 20.4.1).
* `Zset θ K = Γ* ∩ (cl N ∖ N)`: the marginal contact, where `Γ* = ∂K ∩ {z₂ > 0}`.
* `GenSet θ K S`: the hypotheses of Section 20.6.2 on a generating set (`UnsepMax` without the
  two non-separation conditions).

## Section 20.7

* `Lfun x = L(x) = min_{0 ≤ t ≤ x} (sec(x − t) + t/2)` and `δstar = δ*` (Lemma 20.7.4).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## Section 20.2.1: polygon caps -/

/-- The mesh `Θ_n = {jδ : 1 ≤ j < n}`, `δ = θ/n`. -/
abbrev meshO (θ : ℝ) (n : ℕ) : Finset ℝ := uniformAngles θ n

/-- `Θ⋄_n = α(Θ_n) ∪ β(Θ_n) ∪ {π/2}`. -/
def diamondO (θ : ℝ) (n : ℕ) : Set ℝ :=
  al θ '' (meshO θ n : Set ℝ) ∪ be '' (meshO θ n : Set ℝ) ∪ {π / 2}

/-- A **polygon cap** (Section 20.2.1): a cap of the form `K = P ∩ ⋂_{ψ ∈ Θ⋄_n} H_K(ψ)`. -/
def IsPolyCapO (θ : ℝ) (n : ℕ) (K : Set ℝ²) : Prop :=
  IsCapI θ K ∧ K = Hstrip ∩ ⋂ ψ ∈ diamondO θ n, hpLe ψ (supportFn K ψ)

/-- `N_n(K) = ⋃_{t ∈ Θ_n} W_K(t)`. -/
def nicheN (θ : ℝ) (n : ℕ) (K : Set ℝ²) : Set ℝ² := ⋃ t ∈ meshO θ n, wedgeS θ K t

/-- `A_n(K) = |K ∖ N_n(K)|`. -/
def areaN (θ : ℝ) (n : ℕ) (K : Set ℝ²) : ℝ≥0∞ := volume (K \ nicheN θ n K)

/-- `C⁺_η`: the polygon obtained from `K` by raising the supporting line with normal `ψ₀` by `η`,
leaving every other constraint of `Θ⋄_n` fixed. -/
def raiseO (θ : ℝ) (n : ℕ) (K : Set ℝ²) (ψ₀ η : ℝ) : Set ℝ² :=
  Hstrip ∩ ⋂ ψ ∈ diamondO θ n, hpLe ψ (supportFn K ψ + if ψ = ψ₀ then η else 0)

/-- **(20.4)**: the first variation has error at most `εδ`, `δ = θ/n`, at every floating normal
(`α(t)` or `β(t)` with `t ∈ Θ_n`):
`limsup_{η↓0} (A_n(C⁺_η) − A_n(K))/η ≤ εδ`. The `limsup` bound is written as: for every
`ε' > εδ`, eventually as `η ↓ 0` the difference quotient is at most `ε'`. -/
def FirstVar204 (θ : ℝ) (n : ℕ) (ε : ℝ) (K : Set ℝ²) : Prop :=
  ∀ t ∈ meshO θ n, ∀ ψ₀ ∈ ({al θ t, be t} : Set ℝ), ∀ ε' > ε * (θ / n),
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ((areaN θ n (raiseO θ n K ψ₀ η)).toReal - (areaN θ n K).toReal) / η ≤ ε'

/-- **The hypotheses of Theorem 20.2.3**: polygon caps `K_i → K` (Hausdorff distance) on refining
dyadic meshes `Θ_{n_i}`, `n_i = 2^{k_i + 2} ≥ 4` with `k_i` strictly increasing, satisfying
`A_{n_i}(K_i) ≥ µ*_I` and (20.4) with errors `ε_i ≥ 0`, `ε_i → 0`. -/
structure AppSeq2023 (θ : ℝ) (K : Set ℝ²) : Prop where
  compact : IsCompact K
  nonempty : K.Nonempty
  seq : ∃ (k : ℕ → ℕ) (Ks : ℕ → Set ℝ²) (εs : ℕ → ℝ), StrictMono k ∧
    (∀ i, IsPolyCapO θ (2 ^ (k i + 2)) (Ks i)) ∧
    Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0) ∧
    (∀ i, muI θ ≤ areaN θ (2 ^ (k i + 2)) (Ks i)) ∧
    (∀ i, 0 ≤ εs i) ∧ (∀ i, FirstVar204 θ (2 ^ (k i + 2)) (εs i) (Ks i)) ∧
    Tendsto εs atTop (𝓝 0)

/-! ## Section 20.2.2: exposed length -/

/-- `⋃_{ψ ∈ V} e_K(ψ)`: the points of `∂K` with an outer normal in `V`. -/
def normPre (K : Set ℝ²) (V : Set ℝ) : Set ℝ² := ⋃ ψ ∈ V, edge K ψ

/-- The exposed measure `σ_{K,exp}(V)`: the length of the part of `∂K ∖ cl N(K)` with an outer
normal in `V` (Section 20.2.2). -/
def expLen (θ : ℝ) (K : Set ℝ²) (V : Set ℝ) : ℝ≥0∞ :=
  Measure.hausdorffMeasure 1 (normPre K V \ closure (nicheI θ K))

/-- The exposed measure of a polygon on the mesh `Θ_n`, with `N_n` in place of `N`
(Section 20.2.2). -/
def expLenN (θ : ℝ) (n : ℕ) (K : Set ℝ²) (V : Set ℝ) : ℝ≥0∞ :=
  Measure.hausdorffMeasure 1 (normPre K V \ closure (nicheN θ n K))

/-- **The refined law on the exposed set** (Theorem 20.2.3(b)), in interval form.

* On `α([0, θ))` there is a bounded measurable density `ρ` with
  `σ_{K,exp}(α([a, b])) ≤ ∫_a^b ρ` for `0 ≤ a ≤ b < θ`.
* Almost everywhere on `[0, θ)`: `ρ ≤ Λ(G)`, `ρ ≤ G⁻` if `F < 0`, `ρ ≤ Λ⁺(G)` if `F > 0`, and
  `ρ = 0` if `q₂ < 0`.
* The reflected statements hold on `β((0, θ])`. -/
structure ExpLaw (θ : ℝ) (K : Set ℝ²) : Prop where
  alpha : ∃ ρ : ℝ → ℝ, Measurable ρ ∧ (∃ C : ℝ, ∀ t, |ρ t| ≤ C) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b < θ →
      expLen θ K (al θ '' Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ρ t)) ∧
    ∀ᵐ t, t ∈ Ico 0 θ →
      ρ t ≤ lawAbs (armG θ K t) ∧
      (armF θ K t < 0 → ρ t ≤ max (-armG θ K t) 0) ∧
      (0 < armF θ K t → ρ t ≤ lawPlus (armG θ K t)) ∧
      (cornerH θ K t < 0 → ρ t = 0)
  beta : ∃ ρ : ℝ → ℝ, Measurable ρ ∧ (∃ C : ℝ, ∀ t, |ρ t| ≤ C) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → b ≤ θ →
      expLen θ K (be '' Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ρ t)) ∧
    ∀ᵐ t, t ∈ Ioc 0 θ →
      ρ t ≤ lawAbs (armF θ K t) ∧
      (armG θ K t < 0 → ρ t ≤ max (-armF θ K t) 0) ∧
      (0 < armG θ K t → ρ t ≤ lawPlus (armF θ K t)) ∧
      (cornerH θ K t < 0 → ρ t = 0)

/-! ## Section 20.4: the contact sets and the conclusions of Theorem 20.4.2(a) -/

/-- `Γ_K`: the part of `∂K` with normals in `α([0, θ)) ∪ β((0, θ])`. -/
def GammaK (θ : ℝ) (K : Set ℝ²) : Set ℝ² := normPre K (al θ '' Ico 0 θ ∪ be '' Ioc 0 θ)

/-- `Γ°_K`: the part of `∂K` with normals in `α((0, θ)) ∪ β((0, θ))`. -/
def GammaO (θ : ℝ) (K : Set ℝ²) : Set ℝ² := normPre K (al θ '' Ioo 0 θ ∪ be '' Ioo 0 θ)

/-- The refined law for the full density (proof of Theorem 20.4.2) a.e. on a set `s`. -/
def RefinedLawOn (θ : ℝ) (K : Set ℝ²) (s : Set ℝ) : Prop :=
  (∀ᵐ t, t ∈ s →
    rhoAl θ K t ≤ lawAbs (armG θ K t) ∧
    (armF θ K t < 0 → rhoAl θ K t ≤ max (-armG θ K t) 0) ∧
    (0 < armF θ K t → rhoAl θ K t ≤ lawPlus (armG θ K t)) ∧
    (armF θ K t = 0 → rhoAl θ K t = 1 + armG θ K t ∧ armG θ K t ≤ -(1 / 3))) ∧
  (∀ᵐ t, t ∈ s →
    rhoBe K t ≤ lawAbs (armF θ K t) ∧
    (armG θ K t < 0 → rhoBe K t ≤ max (-armF θ K t) 0) ∧
    (0 < armG θ K t → rhoBe K t ≤ lawPlus (armF θ K t)) ∧
    (armG θ K t = 0 → rhoBe K t = 1 + armF θ K t ∧ armF θ K t ≤ -(1 / 3)))

/-- (20.6) a.e. on a set `s`: `ρ_α = ρ_β = 0` where `q₂ < 0`. -/
def Eq206On (θ : ℝ) (K : Set ℝ²) (s : Set ℝ) : Prop :=
  ∀ᵐ t, t ∈ s → cornerH θ K t < 0 → rhoAl θ K t = 0 ∧ rhoBe K t = 0

theorem refinedLawOn_Icc_iff {θ : ℝ} {K : Set ℝ²} :
    RefinedLawOn θ K (Icc 0 θ) ↔ RefinedLaw θ K := Iff.rfl

theorem eq206On_Icc_iff {θ : ℝ} {K : Set ℝ²} : Eq206On θ K (Icc 0 θ) ↔ Eq206 θ K := Iff.rfl

/-- **The conclusions of Theorem 20.4.2(a)** on the open interval `(0, θ)`.

* `K` is a grounded cap, and `σ_K` has no atoms at the normals `α(t)`, `β(t)`, `0 < t < θ`.
  Indeed `σ_K` is absolutely continuous on `α((0, θ)) ∪ β((0, θ))`, so `ρ_α = a'' + a` and
  `ρ_β = b'' + b` are its densities.
* `F`, `G` are continuous on `(0, θ)`, `ρ_α`, `ρ_β` are locally integrable there, and the
  kinematic equations (19.5), `sF' = 1 + G + cF − ρ_α` and `sG' = −1 − F − cG + ρ_β`
  (`c < 0`), hold in integrated form on every `[a, b] ⊂ (0, θ)`.
* The refined law and (20.6) hold a.e. on `(0, θ)`. -/
structure Sec208Open (θ : ℝ) (K : Set ℝ²) : Prop where
  isCap : IsCapI θ K
  grounded : IsGrounded K
  ac : (sigmaK K).restrict (al θ '' Ioo 0 θ ∪ be '' Ioo 0 θ) ≪ volume
  contF : ContinuousOn (armF θ K) (Ioo 0 θ)
  contG : ContinuousOn (armG θ K) (Ioo 0 θ)
  intAl : ∀ a ∈ Ioo 0 θ, ∀ b ∈ Ioo 0 θ, IntervalIntegrable (rhoAl θ K) volume a b
  intBe : ∀ a ∈ Ioo 0 θ, ∀ b ∈ Ioo 0 θ, IntervalIntegrable (rhoBe K) volume a b
  kinF : ∀ a ∈ Ioo 0 θ, ∀ b ∈ Ioo 0 θ, armF θ K b = armF θ K a +
    ∫ x in a..b, (1 + armG θ K x + cos θ * armF θ K x - rhoAl θ K x) / sin θ
  kinG : ∀ a ∈ Ioo 0 θ, ∀ b ∈ Ioo 0 θ, armG θ K b = armG θ K a +
    ∫ x in a..b, (-1 - armF θ K x - cos θ * armG θ K x + rhoBe K x) / sin θ
  law : RefinedLawOn θ K (Ioo 0 θ)
  eq206 : Eq206On θ K (Ioo 0 θ)

/-! ## Sections 20.5 and 20.7: floor, top and slices -/

/-- The abscissae of the points of `K` at height `y`. -/
def sliceX (K : Set ℝ²) (y : ℝ) : Set ℝ := {x | !₂[x, y] ∈ K}

/-- `L(y)`: the left end of the slice `K ∩ {z₂ = y}`. -/
def sliceL (K : Set ℝ²) (y : ℝ) : ℝ := sInf (sliceX K y)

/-- `R(y)`: the right end of the slice `K ∩ {z₂ = y}`. -/
def sliceR (K : Set ℝ²) (y : ℝ) : ℝ := sSup (sliceX K y)

/-- `V_{L,1}`. -/
def floorL (K : Set ℝ²) : ℝ := sliceL K 0

/-- `V_{R,1}`. -/
def floorR (K : Set ℝ²) : ℝ := sliceR K 0

/-- `ℓ_bot = V_{R,1} − V_{L,1}`. -/
def floorLen (K : Set ℝ²) : ℝ := floorR K - floorL K

/-- The floor vertices `V_L`, `V_R`. -/
def VL (K : Set ℝ²) : ℝ² := !₂[floorL K, 0]
def VR (K : Set ℝ²) : ℝ² := !₂[floorR K, 0]

/-- `T_{L,1}`, `T_{R,1}`: the ends of the top edge `K ∩ {z₂ = 1}`. -/
def topL (K : Set ℝ²) : ℝ := sliceL K 1
def topR (K : Set ℝ²) : ℝ := sliceR K 1

/-- `ℓ_top = T_{R,1} − T_{L,1}`. -/
def topLen (K : Set ℝ²) : ℝ := topR K - topL K

/-- `Q(C) = √(1 − C²) (5/2 − C − C/(2(1 + C)))`, `C = cos(θ/2)` (Proposition 20.5.2). -/
def Qfl (θ : ℝ) : ℝ :=
  √(1 - cos (θ / 2) ^ 2) * (5 / 2 - cos (θ / 2) - cos (θ / 2) / (2 * (1 + cos (θ / 2))))

/-! ## Section 20.6 -/

/-- `A_z(w) = z · u_α(w) − (a(w) − 1)`: the signed distance of `z` beyond the inner `α`-wall
at time `w`. -/
def Aval (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (w : ℝ) : ℝ :=
  ⟪z, u (al θ w)⟫ - (supportFn K (al θ w) - 1)

/-- `B_z(w) = z · u_β(w) − (b(w) − 1)`. -/
def Bval (K : Set ℝ²) (z : ℝ²) (w : ℝ) : ℝ :=
  ⟪z, u (be w)⟫ - (supportFn K (be w) - 1)

/-- The marginal contact `Γ* ∩ (cl N ∖ N)`, `Γ* = ∂K ∩ {z₂ > 0}` (Section 20.6). -/
def Zset (θ : ℝ) (K : Set ℝ²) : Set ℝ² :=
  frontier K ∩ {z | 0 < z 1} ∩ (closure (nicheI θ K) \ nicheI θ K)

/-- The exposed part `Γ* ∖ cl N` of the boundary above the floor (Section 20.6). -/
def Eset (θ : ℝ) (K : Set ℝ²) : Set ℝ² :=
  (frontier K ∩ {z | 0 < z 1}) \ closure (nicheI θ K)

/-- The hypotheses of **Section 20.6.2** on a generating set: `K` is a maximizing cap and
`S ⊆ K ∖ N(K)` is compact and nonempty, with `h_S = h_K` on `J` and an interval as projection.
(`UnsepMax` adds that neither `S` nor its reflection admits the separation (20.8).) -/
structure GenSet (θ : ℝ) (K S : Set ℝ²) : Prop where
  cap : IsCapI θ K
  area : areaI θ K = muI θ
  compact : IsCompact S
  nonempty : S.Nonempty
  sub : S ⊆ K \ nicheI θ K
  supp : ∀ ψ ∈ Jθ θ, supportFn S ψ = supportFn K ψ
  proj : ∃ a b : ℝ, projX S = Icc a b

theorem UnsepMax.genSet {θ : ℝ} {K S : Set ℝ²} (h : UnsepMax θ K S) : GenSet θ K S :=
  ⟨h.cap, h.area, h.compact, h.nonempty, h.sub, h.supp, h.proj⟩

/-! ## Section 20.7 -/

/-- `L(x) = min_{0 ≤ t ≤ x} (sec(x − t) + t/2)` (Lemma 20.7.4). -/
def Lfun (x : ℝ) : ℝ := sInf ((fun t => 1 / cos (x - t) + t / 2) '' Icc 0 x)

/-- `δ*`, where `sec'(δ*) = 1/2`, i.e. `sin δ* = √2 − 1` (Lemma 20.7.4). -/
def δstar : ℝ := arcsin (√2 - 1)

end AngledSofa.Obtuse.PatternI.C2076
