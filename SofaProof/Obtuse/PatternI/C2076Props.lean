import SofaProof.Obtuse.PatternI.C2076Defs
import SofaProof.Obtuse.PatternI.C2076Tight

/-!
# The named steps of Corollary 20.7.6(a) (Sections 20.2–20.7)

`Cor2076` (`S2088Defs.lean`) says that for `π/2 < θ ≤ θc` a maximizing cap `K` with an
unseparated generating set `S` is tight, regular, satisfies the refined law and (20.6) a.e. on
`[0, θ]`, and has `F(0) = G(θ) = c/s²`. Here we state the paper results it rests on, each as a
named `Prop` cited by its printed number, and prove `Cor2076` from them (`cor2076_of`).

The definitions are in `C2076Defs.lean`. Each `Prop` carries the hypotheses that its printed
proof uses. Where a printed statement says "under the hypotheses of Theorem 20.2.3", and the
printed proof uses only its conclusions, we state it with those conclusions (`IsCapI`,
`IsGrounded`, `areaI = muI`, `ExpLaw`, the floor width `ℓ_bot > 1/s`). Dependencies between the
steps enter as hypotheses of their proofs (`*_of` theorems), not of the statements.

## The steps

| Lean | Paper |
|---|---|
| `Tight2062` (proved, `C2076.tight2062`) | Section 20.6.2, first paragraph |
| `Len2011` | the identity `H¹ = σ_K` on boundary arcs (used in 20.2.2, 20.4.2, 20.6.3, 20.6.7) |
| `Prop2031` | Proposition 20.3.1 (with the obtuse Lemma 12.2.3) |
| `Lem2021` | Lemma 20.2.1 |
| `Lem2022` | Lemma 20.2.2 |
| `Thm2023` | Theorem 20.2.3 (with (20.5) and the obtuse Lemmas 7.1.2, 7.1.3, 7.3.1) |
| `Cor2024` | Corollary 20.2.4 |
| `Kin195`, `Kin195Open` | the kinematic equations (19.5) (Lemmas 7.1.1, 7.1.4) |
| `Thm2042a`, `Thm2042b` | Theorem 20.4.2(a), (b) |
| `Lem2051`, `Prop2052` | Lemma 20.5.1, Proposition 20.5.2 |
| `Lem2061`, `Lem2062`, `Thm2063` | Lemmas 20.6.1, 20.6.2, Theorem 20.6.3 |
| `Lem2066`, `Prop2067` | Lemma 20.6.6, Proposition 20.6.7 |
| `Prop2072`, `Lem2073`, `Lem2074`, `Thm2075` | Proposition 20.7.2, Lemmas 20.7.3, 20.7.4, Theorem 20.7.5 |

Lemma 20.7.1 is `Lem2071` of `S2088Defs.lean`.

## Main statements

* `cor2076_of`: **Corollary 20.7.6(a)** from Proposition 20.3.1, Theorem 20.2.3,
  Proposition 20.6.7, Theorem 20.7.5 and Theorem 20.4.2(b).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ## Section 20.6.2: tightness -/

/-- **Tightness** (Section 20.6.2): "Suppose `S ⊆ K ∖ N(K)` is compact with interval projection
and `h_S = h_K` on `J`. Then … every supporting face with normal in `J` meets `S`. Thus `K` is
tight." Proved: `C2076.tight2062`. -/
def Tight2062 : Prop := ∀ θ : ℝ, ∀ K S : Set ℝ², UnsepMax θ K S → IsTight θ K

theorem tight2062_holds : Tight2062 := fun _ _ _ h => tight2062 h

/-! ## Boundary length -/

/-- **Boundary length is the surface area measure.** For a convex body `K` with interior and
`a ≤ b ≤ a + 2π`, the length `H¹` of the part `⋃_{ψ ∈ (a, b]} e_K(ψ)` of `∂K` with normals in
`(a, b]` is `σ_K((a, b])`. This is the identification of `σ_K` with "the image under the outer
normal map of length on `∂K`" used in Section 20.2.2, in the proofs of Theorem 20.4.2(a),
Theorem 20.6.3 and Proposition 20.6.7. -/
def Len2011 : Prop :=
  ∀ K : Set ℝ², IsCompact K → Convex ℝ K → (interior K).Nonempty →
    ∀ a b : ℝ, a ≤ b → b - a ≤ 2 * π →
      Measure.hausdorffMeasure 1 (normPre K (Ioc a b)) = sigmaK K (Ioc a b)

/-! ## Sections 20.2 and 20.3: polygon caps and the refined law -/

/-- **Proposition 20.3.1** (first-order structure of every maximizer): "Let `π/2 < θ ≤ θc` and
let `K*` be a cap with `A(K*) = M`. Then `K*` admits an approximating sequence as in
Theorem 20.2.3." Here `M = µ*_I`. The proof takes the penalized maximizers of Lemma 12.2.3 in its
obtuse version (`ω = θ`, `A_n(K) = |K ∖ N_n(K)|`, `M = µ*_I`). -/
def Prop2031 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², IsCapI θ K → areaI θ K = muI θ →
    AppSeq2023 θ K

/-- **Lemma 20.2.1** (first variation): "Let `K` satisfy (20.4) and `t ∈ Θ_n`. Then
`σ^exp ≤ H¹(U_t) + εδ`. If `q_K(t) · e₂ < 0`, then `σ^exp ≤ εδ`. The mirror statements hold
for the sides with normals `β(t)` and the rays `q_K(t) + λ v_β(t)`."

Here `σ^exp = H¹(e_K(α(t)) ∖ cl N_n(K))`, `r_t(λ) = q_K(t) − λ v_α(t)`,
`Θ'_t = {t − δ, t + δ} ∩ Θ_n` and `U_t = {λ ≥ 0 : r_t(λ) ∉ W_K(u) for all u ∈ Θ'_t}`, with
`δ = θ/n` and `n = 2^{k+2}`. -/
def Lem2021 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ (k : ℕ) (ε : ℝ) (K : Set ℝ²),
    IsPolyCapO θ (2 ^ (k + 2)) K → 0 ≤ ε → FirstVar204 θ (2 ^ (k + 2)) ε K →
    ∀ t ∈ meshO θ (2 ^ (k + 2)),
      (expLenN θ (2 ^ (k + 2)) K {al θ t} ≤
          volume {l : ℝ | 0 ≤ l ∧ ∀ w ∈ meshO θ (2 ^ (k + 2)),
            (w = t - θ / 2 ^ (k + 2) ∨ w = t + θ / 2 ^ (k + 2)) →
              innerC θ K t - l • v (al θ t) ∉ wedgeS θ K w} +
            ENNReal.ofReal (ε * (θ / 2 ^ (k + 2))) ∧
        (cornerH θ K t < 0 →
          expLenN θ (2 ^ (k + 2)) K {al θ t} ≤ ENNReal.ofReal (ε * (θ / 2 ^ (k + 2))))) ∧
      (expLenN θ (2 ^ (k + 2)) K {be t} ≤
          volume {l : ℝ | 0 ≤ l ∧ ∀ w ∈ meshO θ (2 ^ (k + 2)),
            (w = t - θ / 2 ^ (k + 2) ∨ w = t + θ / 2 ^ (k + 2)) →
              innerC θ K t + l • v (be t) ∉ wedgeS θ K w} +
            ENNReal.ofReal (ε * (θ / 2 ^ (k + 2))) ∧
        (cornerH θ K t < 0 →
          expLenN θ (2 ^ (k + 2)) K {be t} ≤ ENNReal.ofReal (ε * (θ / 2 ^ (k + 2)))))

/-- **Lemma 20.2.2** (persistence of exposed length): "Suppose polygon caps `K_i` converge to a
cap `K` with interior. For every open set `V` of normals,
`σ_{K,exp}(V) ≤ liminf_i σ_{K_i,exp}(V)`." For the polygons, `N_{n_i}` is used in the
definition of the exposed measure. -/
def Lem2022 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ (k : ℕ → ℕ) (Ks : ℕ → Set ℝ²) (K : Set ℝ²),
    (∀ i, IsPolyCapO θ (2 ^ (k i + 2)) (Ks i)) → IsCapI θ K → (interior K).Nonempty →
    Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0) →
    ∀ V : Set ℝ, IsOpen V →
      expLen θ K V ≤ liminf (fun i => expLenN θ (2 ^ (k i + 2)) (Ks i) V) atTop

/-- **Theorem 20.2.3** (refined balancing law): "Let `π/2 < θ ≤ θc` and let polygon caps
`K_i → K` on refining dyadic meshes satisfy `A_{n_i}(K_i) ≥ µ*_I` and (20.4) with `ε_i → 0`.
(a) `K` is a grounded cap with `A(K) = µ*_I`. (b) On `α([0, θ))` the exposed measure has bounded
density `ρ^exp_α` in the time variable. Almost everywhere, `ρ^exp_α ≤ Λ(G)`, `ρ^exp_α ≤ G⁻` if
`F < 0`, `ρ^exp_α ≤ Λ⁺(G)` if `F > 0`. The reflected inequalities hold on `β((0, θ])`. In
addition, `ρ^exp_α = ρ^exp_β = 0` a.e. on `{q₂ < 0}`." Part (b) is `ExpLaw θ K`. -/
def Thm2023 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², AppSeq2023 θ K →
    IsCapI θ K ∧ IsGrounded K ∧ areaI θ K = muI θ ∧ ExpLaw θ K

/-- **Corollary 20.2.4** (atoms lie in the closed niche): "Under the hypotheses of
Theorem 20.2.3, every face of positive length with normal in `J ∖ {π/2}` lies in `cl N(K)`." -/
def Cor2024 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², AppSeq2023 θ K →
    ∀ ψ ∈ Jθ θ \ {π / 2}, 0 < edgeLength K ψ → edge K ψ ⊆ closure (nicheI θ K)

/-! ## Section 20.4: regularity from negligible contact -/

/-- **The kinematic equations (19.5)** for a regular cap (Section 19.1, by Lemmas 7.1.1 and
7.1.4): `F`, `G` are continuous on `[0, θ]`, `ρ_α`, `ρ_β` are integrable, and
`sF' + |c|F = 1 + G − ρ_α`, `−sG' + |c|G = 1 + F − ρ_β` hold in integrated form. Since `c < 0`,
these read `sF' = 1 + G + cF − ρ_α` and `sG' = −1 − F − cG + ρ_β`. This statement is the
interface agreed with the proof of Propositions 20.8.5–20.8.6 (`Prop2086`). -/
def Kin195 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ K : Set ℝ², IsRegularCapI θ K →
    ContinuousOn (armF θ K) (Icc 0 θ) ∧ ContinuousOn (armG θ K) (Icc 0 θ) ∧
    IntervalIntegrable (rhoAl θ K) volume 0 θ ∧ IntervalIntegrable (rhoBe K) volume 0 θ ∧
    (∀ t ∈ Icc 0 θ, armF θ K t = armF θ K 0 +
      ∫ x in (0 : ℝ)..t, (1 + armG θ K x + cos θ * armF θ K x - rhoAl θ K x) / sin θ) ∧
    (∀ t ∈ Icc 0 θ, armG θ K t = armG θ K 0 +
      ∫ x in (0 : ℝ)..t, (-1 - armF θ K x - cos θ * armG θ K x + rhoBe K x) / sin θ)

/-- **The kinematic equations (19.5) on the open interval** (Lemmas 7.1.1 and 7.1.4): for a cap
whose surface area measure is absolutely continuous on `α((0, θ)) ∪ β((0, θ))`, `F` and `G` are
continuous on `(0, θ)`, `ρ_α`, `ρ_β` are locally integrable there, and (19.5) holds in integrated
form on every `[a, b] ⊂ (0, θ)`. This is the regularity part of Theorem 20.4.2(a). -/
def Kin195Open : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ K : Set ℝ², IsCapI θ K →
    (sigmaK K).restrict (al θ '' Ioo 0 θ ∪ be '' Ioo 0 θ) ≪ volume →
    ContinuousOn (armF θ K) (Ioo 0 θ) ∧ ContinuousOn (armG θ K) (Ioo 0 θ) ∧
    (∀ a ∈ Ioo 0 θ, ∀ b ∈ Ioo 0 θ, IntervalIntegrable (rhoAl θ K) volume a b) ∧
    (∀ a ∈ Ioo 0 θ, ∀ b ∈ Ioo 0 θ, IntervalIntegrable (rhoBe K) volume a b) ∧
    (∀ a ∈ Ioo 0 θ, ∀ b ∈ Ioo 0 θ, armF θ K b = armF θ K a +
      ∫ x in a..b, (1 + armG θ K x + cos θ * armF θ K x - rhoAl θ K x) / sin θ) ∧
    (∀ a ∈ Ioo 0 θ, ∀ b ∈ Ioo 0 θ, armG θ K b = armG θ K a +
      ∫ x in a..b, (-1 - armF θ K x - cos θ * armG θ K x + rhoBe K x) / sin θ)

/-- **Theorem 20.4.2(a)** (regularity from negligible contact): "Let `K_i → K` satisfy the
hypotheses of Theorem 20.2.3. If `H¹(Γ°_K ∩ cl N(K)) = 0`, then `σ_K` has no atoms at the
normals `α(t)`, `β(t)`, `0 < t < θ`; `a` and `b` are `C¹` on `(0, θ)` with locally absolutely
continuous derivatives; `ρ_α = a'' + a`, `ρ_β = b'' + b` are locally integrable on `(0, θ)`;
`F`, `G` are continuous and locally absolutely continuous on `(0, θ)` and satisfy (19.5); and the
refined law holds a.e. on `(0, θ)`, with (20.6) `ρ_α = ρ_β = 0` a.e. on `{q₂ < 0}`."

The printed proof uses the hypotheses of Theorem 20.2.3 only through its conclusions (a grounded
cap, and the refined law on the exposed set, `ExpLaw`); we state it with those. -/
def Thm2042a : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², IsCapI θ K → IsGrounded K → ExpLaw θ K →
    Measure.hausdorffMeasure 1 (GammaO θ K ∩ closure (nicheI θ K)) = 0 → Sec208Open θ K

/-- **Theorem 20.4.2(b)**: "If (X♮) holds, i.e. `H¹(Γ_K ∩ cl N(K)) = 0`, then moreover `σ_K`
has no atoms at `α(0)`, `β(θ)`: `K` is a regular cap, the refined law and (20.6) hold a.e. on
`[0, θ]`, and `F(0) = G(θ) = c/s²`." The conclusion is `Sec208Hyp θ K`. As for part (a), the
hypotheses of Theorem 20.2.3 enter through its conclusions. -/
def Thm2042b : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², IsCapI θ K → IsGrounded K → ExpLaw θ K →
    Measure.hausdorffMeasure 1 (GammaK θ K ∩ closure (nicheI θ K)) = 0 → Sec208Hyp θ K

/-! ## Section 20.5: the floor width -/

/-- **Lemma 20.5.1** (slices of a grounded cap): "Let `K` be a grounded cap. Then
`R(y) ≤ V_{R,1} − y cot θ` and `L(y) ≥ V_{L,1} + y cot θ`; so `D(y) ≤ ℓ_bot + ηy`,
`V_R ∈ e_K(α(0))`, `V_L ∈ e_K(β(θ))`, and `q₁(0) = V_{R,1} − 1/s`, `q₁(θ) = V_{L,1} + 1/s`."
Here `0 ≤ y ≤ 1`, `D = R − L` and `η = −2 cot θ`. -/
def Lem2051 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ K : Set ℝ², IsCapI θ K → IsGrounded K →
    (∀ y ∈ Icc (0 : ℝ) 1,
      sliceR K y ≤ floorR K - y * (cos θ / sin θ) ∧
      floorL K + y * (cos θ / sin θ) ≤ sliceL K y ∧
      sliceR K y - sliceL K y ≤ floorLen K + -2 * (cos θ / sin θ) * y) ∧
    VR K ∈ edge K (al θ 0) ∧ VL K ∈ edge K (be θ) ∧
    innerC θ K 0 0 = floorR K - 1 / sin θ ∧ innerC θ K θ 0 = floorL K + 1 / sin θ

/-- **Proposition 20.5.2** (floor width): "For `π/2 < θ ≤ θc` put
`Q(C) = √(1 − C²) (5/2 − C − C/(2(1 + C)))`, `C = cos(θ/2)`. Every grounded cap `K` with
`A(K) > Q(C)` has `ℓ_bot > 1/s`. Moreover `Q(C) < M₀`, so this holds for every maximizing cap by
Corollary 16.6.2. Hence `V_R ∈ cl W(θ)` and `V_L ∈ cl W(0)` by Lemma 20.5.1." Here
`M₀ = T(θc)`. -/
def Prop2052 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc →
    (∀ K : Set ℝ², IsCapI θ K → IsGrounded K → ENNReal.ofReal (Qfl θ) < areaI θ K →
      1 / sin θ < floorLen K) ∧
    Qfl θ < Tarea θc ∧
    ∀ K : Set ℝ², IsCapI θ K → IsGrounded K → areaI θ K = muI θ →
      1 / sin θ < floorLen K ∧ VR K ∈ closure (wedgeS θ K θ) ∧ VL K ∈ closure (wedgeS θ K 0)

/-! ## Section 20.6: no marginal contact, no interior atoms -/

/-- **Lemma 20.6.1** (two support estimates):
"(a) If `z ∈ e_K(α(t))`, `t < θ`, then `(r − z) · u_α(u) ≤ (r₂ − z₂) sin(u − t)/sin(θ − t)` for
all `r ∈ K`, `u ∈ [0, θ]`. Hence `A_z(u) ≥ 1 − z₂ sin(t − u)/sin(θ − t) > 0` for
`0 < u < t ≤ θ/2`. (b) If `z ∈ e_K(α(t))` and `u − t ≥ π − θ`, then `B_z(u) ≤ 1 − ℓ_bot s < 0`.
The mirror statements hold for the faces with normals `β(t)`."

The strict sign `1 − ℓ_bot s < 0` in (b) is `ℓ_bot > 1/s` (Proposition 20.5.2); we state the
bound `B_z(u) ≤ 1 − ℓ_bot s` for every grounded cap. The mirror image of (a) is at
`t' = θ − t`, `u' = θ − u`. -/
def Lem2061 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², IsCapI θ K → IsGrounded K →
    (∀ t ∈ Ico 0 θ, ∀ z ∈ edge K (al θ t),
      (∀ r ∈ K, ∀ w ∈ Icc 0 θ, ⟪r - z, u (al θ w)⟫ ≤ (r 1 - z 1) * sin (w - t) / sin (θ - t)) ∧
      ∀ w : ℝ, 0 < w → w < t → t ≤ θ / 2 →
        1 - z 1 * sin (t - w) / sin (θ - t) ≤ Aval θ K z w ∧
          0 < 1 - z 1 * sin (t - w) / sin (θ - t)) ∧
    (∀ t ∈ Ioc 0 θ, ∀ z ∈ edge K (be t),
      (∀ r ∈ K, ∀ w ∈ Icc 0 θ, ⟪r - z, u (be w)⟫ ≤ (r 1 - z 1) * sin (t - w) / sin t) ∧
      ∀ w : ℝ, w < θ → t < w → θ / 2 ≤ t →
        1 - z 1 * sin (w - t) / sin t ≤ Bval K z w ∧ 0 < 1 - z 1 * sin (w - t) / sin t) ∧
    (∀ t ∈ Icc 0 θ, ∀ z ∈ edge K (al θ t), ∀ w ∈ Icc 0 θ, π - θ ≤ w - t →
      Bval K z w ≤ 1 - floorLen K * sin θ) ∧
    (∀ t ∈ Icc 0 θ, ∀ z ∈ edge K (be t), ∀ w ∈ Icc 0 θ, π - θ ≤ t - w →
      Aval θ K z w ≤ 1 - floorLen K * sin θ)

/-- **Lemma 20.6.2** (marginal contact lies on the corner path): "For `H¹`-almost every
`p ∈ Γ* ∩ (cl N ∖ N)` the following holds. `p` has a unique outer normal `n`; every
`u ∈ [0, θ]` with `p ∈ cl W(u)` (an active parameter) has `p = q(u)`; and at every active `u`
we have that `q` is differentiable at `u`, `q'(u) ≠ 0` is tangent to `∂K` at `p`, and, with
`F(u)`, `G(u)` defined by `q'(u) = G(u) v_α(u) + F(u) v_β(u)`,
`F(u) > 0`, `G(u) > 0`, `n ∈ {x u_α(u) + y u_β(u) : x, y > 0}`."

Throughout Section 20.6, `K` is grounded with `ℓ_bot > 1/s` (the printed proof uses
Lemma 20.6.1(b)). -/
def Lem2062 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², IsCapI θ K → IsGrounded K →
    1 / sin θ < floorLen K →
    ∀ᵐ p ∂(Measure.hausdorffMeasure 1).restrict (Zset θ K), ∃ ν : ℝ,
      (∀ ψ : ℝ, p ∈ edge K ψ ↔ ∃ k : ℤ, ψ = ν + 2 * π * k) ∧
      ∀ w ∈ Icc 0 θ, p ∈ closure (wedgeS θ K w) →
        p = innerC θ K w ∧ ∃ F G : ℝ,
          HasDerivAt (innerC θ K) (G • v (al θ w) + F • v (be w)) w ∧
          G • v (al θ w) + F • v (be w) ≠ 0 ∧ ⟪G • v (al θ w) + F • v (be w), u ν⟫ = 0 ∧
          0 < F ∧ 0 < G ∧ ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ u ν = x • u (al θ w) + y • u (be w)

/-- **Theorem 20.6.3** (no marginal contact and a balance identity): "`L_z = 0` and
`L_e = 2M`", where `Γ* = ∂K ∩ {z₂ > 0}`, `L_e = H¹(Γ* ∖ cl N)`, `L_z = H¹(Γ* ∩ (cl N ∖ N))`,
`M = A(K) = µ*_I`. Throughout Section 20.6, `K` is a grounded cap with `A(K) = µ*_I` and
`ℓ_bot > 1/s` (Theorem 20.2.3(a), Proposition 20.5.2). -/
def Thm2063 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K : Set ℝ², IsCapI θ K → IsGrounded K →
    areaI θ K = muI θ → 1 / sin θ < floorLen K →
    Measure.hausdorffMeasure 1 (Zset θ K) = 0 ∧
      Measure.hausdorffMeasure 1 (Eset θ K) = 2 * areaI θ K

/-- **Lemma 20.6.6** (a face crossing the niche separates the generating set): "If `e_K(α(t))`
with `0 < t < θ` meets `W(u)`, then the two closed sets `R`, `L` defined above at `u` separate
`S` and have a common supporting line satisfying (20.8). The reflected statement holds for `β`."
The reflected statement is the separation (20.8) for the reflection of `S`. The standing
hypotheses are those of Section 20.6.2 (`GenSet`), with `K` grounded and `ℓ_bot > 1/s`. -/
def Lem2066 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K S : Set ℝ², GenSet θ K S → IsGrounded K →
    1 / sin θ < floorLen K → ∀ t ∈ Ioo 0 θ, ∀ w ∈ Icc 0 θ,
      ((edge K (al θ t) ∩ wedgeS θ K w).Nonempty → Separation θ S) ∧
      ((edge K (be t) ∩ wedgeS θ K w).Nonempty → Separation θ (reflectX S))

/-- **Proposition 20.6.7** (no interior atoms): "If neither `S` nor its reflection in a vertical
line admits the separation (20.8), no face `e_K(α(t))` or `e_K(β(t))` with `0 < t < θ` meets
`N(K)`, and all are singletons. Moreover `H¹(Γ°_K ∩ cl N(K)) = 0` and Theorem 20.4.2(a)
applies." Here `K` is a maximizing cap and, by Proposition 20.3.1, the limit of an approximating
sequence as in Theorem 20.2.3. -/
def Prop2067 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K S : Set ℝ², UnsepMax θ K S → AppSeq2023 θ K →
    (∀ t ∈ Ioo 0 θ, Disjoint (edge K (al θ t)) (nicheI θ K) ∧
      Disjoint (edge K (be t)) (nicheI θ K)) ∧
    (∀ t ∈ Ioo 0 θ, edgeLength K (al θ t) = 0 ∧ edgeLength K (be t) = 0) ∧
    Measure.hausdorffMeasure 1 (GammaO θ K ∩ closure (nicheI θ K)) = 0

/-! ## Section 20.7: no end atoms -/

/-- **Proposition 20.7.2** (a unit chord): "Let `e_K(α(0)) = [V_R, p]`, `h = p₂`,
`d(t) = a(t) − p · u_α(t) ≥ 0`, and suppose `h > 0`. Then there is `u` with `π/2 < u < θ`,
`e_K(α(u)) = {p + u_α(u)}`, `[V_R, p) ⊂ W(u)`, `d(u) = 1 = max_{[0,θ]} d`. In particular
`h ≤ 1 − cos(θ − u)`." The upper end of the face is `p = v⁺_K(α(0))`. Section 20.7 continues
under the hypotheses of Proposition 20.6.7. -/
def Prop2072 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K S : Set ℝ², UnsepMax θ K S → AppSeq2023 θ K →
    0 < vtxP K (al θ 0) 1 →
    ∃ w ∈ Ioo (π / 2) θ,
      edge K (al θ w) = {vtxP K (al θ 0) + u (al θ w)} ∧
      segment ℝ (VR K) (vtxP K (al θ 0)) \ {vtxP K (al θ 0)} ⊆ wedgeS θ K w ∧
      supportFn K (al θ w) - ⟪vtxP K (al θ 0), u (al θ w)⟫ = 1 ∧
      (∀ t ∈ Icc 0 θ, supportFn K (al θ t) - ⟪vtxP K (al θ 0), u (al θ t)⟫ ≤ 1) ∧
      vtxP K (al θ 0) 1 ≤ 1 - cos (θ - w)

/-- **Lemma 20.7.3** (the top edge is not longer than the surviving floor):
"`ℓ_top ≤ H¹(S_K ∩ {z₂ = 0})`", where `S_K = K ∖ N(K)`. Section 20.7 continues under the
hypotheses of Proposition 20.6.7. -/
def Lem2073 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K S : Set ℝ², UnsepMax θ K S → AppSeq2023 θ K →
    ENNReal.ofReal (topLen K) ≤ Measure.hausdorffMeasure 1 ((K \ nicheI θ K) ∩ {z | z 1 = 0})

/-- **Lemma 20.7.4** (floor width from two fixed contacts): "Let `0 < δ = θ − π/2 < π/2`,
`sin δ < √3 − 1`, and define `L(x) = min_{0 ≤ t ≤ x} (sec(x − t) + t/2)` (`0 ≤ x ≤ δ`). Then `L`
is convex. It agrees with `sec` up to `δ*`, where `sec'(δ*) = 1/2`, and continues along the
tangent thereafter. Moreover `δ/2 < δ*`, `L(δ) − 1 > (3/4) sin δ (sec δ − 1)` (20.10)." -/
def Lem2074 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < π / 2 → sin δ < √3 - 1 →
    ConvexOn ℝ (Icc 0 δ) Lfun ∧
    (∀ x ∈ Icc 0 δ, x ≤ δstar → Lfun x = 1 / cos x) ∧
    (∀ x ∈ Icc 0 δ, δstar ≤ x → Lfun x = 1 / cos δstar + (x - δstar) / 2) ∧
    sin δstar / cos δstar ^ 2 = 1 / 2 ∧ δ / 2 < δstar ∧
    3 / 4 * sin δ * (1 / cos δ - 1) < Lfun δ - 1

/-- **Theorem 20.7.5** (no end atoms): "For `π/2 < θ ≤ θc`, `K` has no atom at `α(0)` or at
`β(θ)`." Section 20.7 continues under the hypotheses of Proposition 20.6.7. -/
def Thm2075 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ K S : Set ℝ², UnsepMax θ K S → AppSeq2023 θ K →
    edgeLength K (al θ 0) = 0 ∧ edgeLength K (be θ) = 0

/-! ## The assembly -/

/-- `Γ_K ⊆ Γ°_K ∪ e_K(α(0)) ∪ e_K(β(θ))`. -/
theorem gammaK_subset (θ : ℝ) (K : Set ℝ²) :
    GammaK θ K ⊆ GammaO θ K ∪ edge K (al θ 0) ∪ edge K (be θ) := by
  intro p hp
  simp only [GammaK, normPre, mem_iUnion₂] at hp
  obtain ⟨ψ, hψ, hpe⟩ := hp
  rcases hψ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; exact Or.inl (Or.inr hpe)
    · refine Or.inl (Or.inl ?_)
      simp only [GammaO, normPre, mem_iUnion₂]
      exact ⟨_, Or.inl ⟨t, ⟨h, ht.2⟩, rfl⟩, hpe⟩
  · rcases eq_or_lt_of_le ht.2 with h | h
    · subst h; exact Or.inr hpe
    · refine Or.inl (Or.inl ?_)
      simp only [GammaO, normPre, mem_iUnion₂]
      exact ⟨_, Or.inr ⟨t, ⟨ht.1, h⟩, rfl⟩, hpe⟩

/-- (X♮) from the negligible interior contact and the absence of end atoms (proof of
Corollary 20.7.6(a): "Adding these two points to `Γ°_K` adds no length"). -/
theorem xnat_of {θ : ℝ} {K : Set ℝ²} (hK : IsCapI θ K)
    (h0 : Measure.hausdorffMeasure 1 (GammaO θ K ∩ closure (nicheI θ K)) = 0)
    (hα : edgeLength K (al θ 0) = 0) (hβ : edgeLength K (be θ) = 0) :
    Measure.hausdorffMeasure 1 (GammaK θ K ∩ closure (nicheI θ K)) = 0 := by
  have hα' := hausdorffMeasure_edge hK.isCompact hK.nonempty hK.convex (al θ 0)
  have hβ' := hausdorffMeasure_edge hK.isCompact hK.nonempty hK.convex (be θ)
  rw [hα, ENNReal.ofReal_zero] at hα'
  rw [hβ, ENNReal.ofReal_zero] at hβ'
  refine le_antisymm ?_ zero_le
  calc Measure.hausdorffMeasure 1 (GammaK θ K ∩ closure (nicheI θ K))
      ≤ Measure.hausdorffMeasure 1
          ((GammaO θ K ∩ closure (nicheI θ K)) ∪ edge K (al θ 0) ∪ edge K (be θ)) := by
        refine measure_mono fun p hp => ?_
        rcases gammaK_subset θ K hp.1 with (h | h) | h
        · exact Or.inl (Or.inl ⟨h, hp.2⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    _ ≤ Measure.hausdorffMeasure 1 (GammaO θ K ∩ closure (nicheI θ K)) +
          Measure.hausdorffMeasure 1 (edge K (al θ 0)) +
          Measure.hausdorffMeasure 1 (edge K (be θ)) :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ = 0 := by rw [h0, hα', hβ', add_zero, add_zero]

/-- **Corollary 20.7.6(a)** (regularity at both ends) from Proposition 20.3.1 (`Prop2031`),
Theorem 20.2.3 (`Thm2023`), Proposition 20.6.7 (`Prop2067`), Theorem 20.7.5 (`Thm2075`) and
Theorem 20.4.2(b) (`Thm2042b`). Tightness is Section 20.6.2 (`tight2062`). Following the printed
proof: "By Theorem 20.7.5 the two end faces are singletons. Adding these two points to `Γ°_K`
adds no length, so Proposition 20.6.7 gives (X♮). Now apply Theorem 20.4.2(b)." -/
theorem cor2076_of (h2031 : Prop2031) (h2023 : Thm2023) (h2067 : Prop2067) (h2075 : Thm2075)
    (h2042 : Thm2042b) : Cor2076 := by
  intro θ h0 hc K S hU
  have hseq := h2031 θ h0 hc K hU.cap hU.area
  obtain ⟨hcap, hgr, -, hexp⟩ := h2023 θ h0 hc K hseq
  obtain ⟨-, -, hnull⟩ := h2067 θ h0 hc K S hU hseq
  obtain ⟨hα, hβ⟩ := h2075 θ h0 hc K S hU hseq
  exact ⟨tight2062 hU, h2042 θ h0 hc K hcap hgr hexp (xnat_of hcap hnull hα hβ)⟩

end AngledSofa.Obtuse.PatternI.C2076
