import SofaProof.Acute.Arms
import SofaProof.Paper.Ch02_L234

/-!
# Lemma 7.2.1 (Neighboring walls), as printed

**Lemma 7.2.1** (Neighboring walls). Let `0 < δ < min(θ, π − θ)`, `T = tan(δ/2)` and
`p(λ) = q(t) − λ v_α`. Put
`ℓ^± = (1 − cos δ ± sin δ (τ − g^±(t))) / sin(θ ± δ)`.
For a polygon and either available neighbor `t ± δ`, assume that each of the two normal arcs
from `t` to that neighbor has no edge normal in its interior. Then
`p(λ) ∈ H^d(t ± δ) ⟺ λ ≤ ℓ^±`,
`p(λ) ∈ H^b(t + δ) ⟺ λ ≤ f^+ − τ + T`,
`p(λ) ∈ H^b(t − δ) ⟺ λ ≥ f^- − τ − T`.
In particular the two `H^d` cut initial segments of lengths `λ^± = max(0, ℓ^±)` from the ray.
These statements hold for polygons at every `0 < θ < π`.

Here `H^b(u) = H^+(α(u), a(u) − 1)` and `H^d(u) = H^+(β(u), b(u) − 1)` (`Hb`, `Hd`),
`q(t) = q_K(t)` is the inner corner (`Acute.innerC`), `τ = tan(θ/2)`, and `f^±`, `g^±` are the arm
lengths (`Acute.armFp`, `armFm`, `armGp`, `armGm`).

"No edge normal in the interior of the arc from `γ(t)` to `γ(t ± δ)`" is stated as
`σ_K(open arc) = 0`. For a polygon this says that no edge normal lies in the open arc; we state
the lemma for every compact nonempty `K` with this hypothesis, which includes all polygons.
Each of the four equivalences uses only the hypothesis on its own arc. We assume `0 < θ < π`,
`0 < δ`, and `δ < θ` (for `t − δ`) or `δ < π − θ` (for `t + δ`), as needed.

## Proof (as printed)

The absence of intervening edge normals means that each neighboring outer line passes through
the corresponding endpoint `c^±_γ(t)` of the present face, by Proposition 2.3.2 and Lemma 2.2.1
(`lem234_vertex_const`, `lem234_supportFn_gap`). In the frame at that contact, `q − c^±_γ` has
normal coordinate `−1` and tangential coordinate `f^± − τ` for `α`, `τ − g^±` for `β`. Project
onto `cos δ u_γ ± sin δ v_γ` and subtract the projection of `λ v_α` (`lem721_core`).

## Main statements

* `lem721_Hd_next`, `lem721_Hd_prev`: `p(λ) ∈ H^d(t ± δ) ⟺ λ ≤ ℓ^±`.
* `lem721_Hb_next`, `lem721_Hb_prev`: the two `H^b` conditions.
* `lem721_segment_next`, `lem721_segment_prev`: the cut initial segments have length
  `max(0, ℓ^±)`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-- `H^d(u) = H^+(β(u), b(u) − 1)`. -/
def Hd (K : Set ℝ²) (w : ℝ) : Set ℝ² := {p | supportFn K (be w) - 1 ≤ ⟪p, u (be w)⟫}

/-- `H^b(u) = H^+(α(u), a(u) − 1)`. -/
def Hb (θ : ℝ) (K : Set ℝ²) (w : ℝ) : Set ℝ² :=
  {p | supportFn K (al θ w) - 1 ≤ ⟪p, u (al θ w)⟫}

/-- The point `p(λ) = q(t) − λ v_α` of the boundary ray of `W_K(t)` on the inner `α`-line. -/
def rayPt (θ : ℝ) (K : Set ℝ²) (t l : ℝ) : ℝ² := innerC θ K t - l • v (al θ t)

/-- `ℓ^+ = (1 − cos δ + sin δ (τ − g^+(t))) / sin(θ + δ)`. -/
def ellP (θ : ℝ) (K : Set ℝ²) (t δ : ℝ) : ℝ :=
  (1 - cos δ + sin δ * (tan (θ / 2) - armGp θ K t)) / sin (θ + δ)

/-- `ℓ^- = (1 − cos δ − sin δ (τ − g^-(t))) / sin(θ − δ)`. -/
def ellM (θ : ℝ) (K : Set ℝ²) (t δ : ℝ) : ℝ :=
  (1 - cos δ - sin δ * (tan (θ / 2) - armGm θ K t)) / sin (θ - δ)

/-- `⟪z, u(φ + d)⟫ = cos d ⟪z, u_φ⟫ + sin d ⟪z, v_φ⟫`. -/
theorem lem721_inner_u_add (z : ℝ²) (φ d : ℝ) :
    ⟪z, u (φ + d)⟫ = cos d * ⟪z, u φ⟫ + sin d * ⟪z, v φ⟫ := by
  have e : u (φ + d) = cos d • u φ + sin d • v φ := by
    ext i; fin_cases i <;> simp [u, v, cos_add, sin_add] <;> ring
  rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- The common computation: if the neighboring outer line passes through a contact `c` at
normal coordinate `1` above `q`, membership of `q − λ n` in the neighboring half-plane is a
linear condition on `λ`. -/
theorem lem721_core {q c n : ℝ²} {γ d h A B l : ℝ} (hsupp : h = ⟪c, u (γ + d)⟫)
    (hu : ⟪c - q, u γ⟫ = 1) (hv : ⟪c - q, v γ⟫ = A) (hn : ⟪n, u (γ + d)⟫ = B) :
    h - 1 ≤ ⟪q - l • n, u (γ + d)⟫ ↔ cos d + sin d * A + l * B ≤ 1 := by
  have e1 : ⟪q - l • n, u (γ + d)⟫ = ⟪q, u (γ + d)⟫ - l * B := by
    rw [inner_sub_left, real_inner_smul_left, hn]
  have e2 : h - ⟪q, u (γ + d)⟫ = cos d + sin d * A := by
    rw [hsupp, ← inner_sub_left, lem721_inner_u_add, hu, hv, mul_one]
  rw [e1]
  constructor <;> intro H <;> linarith

/-! ## The coordinates of `c − q` -/

section Coord

variable (hθ0 : 0 < θ) (hθπ : θ < π)
include hθ0 hθπ

theorem lem721_sin_ne : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'

theorem lem721_one_add_cos_ne : 1 + cos θ ≠ 0 := by
  have := cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθπ
  rw [cos_pi] at this
  linarith

/-- `q · v_β = y · v_β + τ`. -/
theorem lem721_innerC_v_be (t : ℝ) :
    ⟪innerC θ K t, v (be t)⟫ = ⟪outerC θ K t, v (be t)⟫ + tan (θ / 2) := by
  rw [innerC, inner_sub_left, wθ_eq_u_be_sub (lem721_sin_ne hθ0 hθπ)
    (lem721_one_add_cos_ne hθ0 hθπ), inner_sub_left, real_inner_smul_left, inner_u_v, inner_v_v]
  ring

/-- `q · v_α = y · v_α − τ`. -/
theorem lem721_innerC_v_al (t : ℝ) :
    ⟪innerC θ K t, v (al θ t)⟫ = ⟪outerC θ K t, v (al θ t)⟫ - tan (θ / 2) := by
  rw [innerC, inner_sub_left, wθ_eq_u_al_add (lem721_sin_ne hθ0 hθπ)
    (lem721_one_add_cos_ne hθ0 hθπ), inner_add_left, real_inner_smul_left, inner_u_v, inner_v_v]
  ring

/-- For a contact `c` on the outer `β`-line, `(c − q) · u_β = 1` and
`(c − q) · v_β = (c − y) · v_β − τ`. -/
theorem lem721_coord_be {c : ℝ²} (t : ℝ) (hc : ⟪c, u (be t)⟫ = supportFn K (be t)) :
    ⟪c - innerC θ K t, u (be t)⟫ = 1 ∧
      ⟪c - innerC θ K t, v (be t)⟫ = ⟪c - outerC θ K t, v (be t)⟫ - tan (θ / 2) := by
  refine ⟨?_, ?_⟩
  · rw [inner_sub_left, hc, inner_innerC_u_be (lem721_sin_ne hθ0 hθπ)
      (lem721_one_add_cos_ne hθ0 hθπ)]; ring
  · rw [inner_sub_left, inner_sub_left c, lem721_innerC_v_be hθ0 hθπ]; ring

/-- For a contact `c` on the outer `α`-line, `(c − q) · u_α = 1` and
`(c − q) · v_α = τ − (y − c) · v_α`. -/
theorem lem721_coord_al {c : ℝ²} (t : ℝ) (hc : ⟪c, u (al θ t)⟫ = supportFn K (al θ t)) :
    ⟪c - innerC θ K t, u (al θ t)⟫ = 1 ∧
      ⟪c - innerC θ K t, v (al θ t)⟫ = tan (θ / 2) - ⟪outerC θ K t - c, v (al θ t)⟫ := by
  refine ⟨?_, ?_⟩
  · rw [inner_sub_left, hc, inner_innerC_u_al (lem721_sin_ne hθ0 hθπ)
      (lem721_one_add_cos_ne hθ0 hθπ)]; ring
  · rw [inner_sub_left, inner_sub_left (outerC θ K t), lem721_innerC_v_al hθ0 hθπ]; ring

end Coord

theorem lem721_inner_v_al_u (θ t d : ℝ) : ⟪v (al θ t), u (be t + d)⟫ = sin (θ + d) := by
  rw [inner_v_u_eq_sin]; congr 1; simp only [al, be]; ring

theorem lem721_inner_v_al_u_al (θ t d : ℝ) : ⟪v (al θ t), u (al θ t + d)⟫ = sin d := by
  rw [inner_v_u_eq_sin]; congr 1; ring

/-! ## Lemma 7.2.1 -/

section Main

variable (hK : IsCompact K) (hne : K.Nonempty) (hθ0 : 0 < θ) (hθπ : θ < π) {t δ : ℝ}
  (hδ : 0 < δ)
include hK hne hθ0 hθπ hδ

/-- **Lemma 7.2.1**, the next inner `β`-wall: if the arc `(β(t), β(t + δ))` carries no edge
normal and `δ < π − θ`, then `p(λ) ∈ H^d(t + δ) ⟺ λ ≤ ℓ^+`. -/
theorem lem721_Hd_next (hδπ : δ < π - θ) (harc : sigmaK K (Ioo (be t) (be (t + δ))) = 0)
    (l : ℝ) : rayPt θ K t l ∈ Hd K (t + δ) ↔ l ≤ ellP θ K t δ := by
  have hb : be (t + δ) = be t + δ := by simp only [be]; ring
  have hlt : be t < be (t + δ) := by rw [hb]; linarith
  have hsupp := lem234_supportFn_gap hK hne hlt harc (right_mem_Icc.2 hlt.le)
  rw [hb] at hsupp
  obtain ⟨hu, hv⟩ := lem721_coord_be (K := K) hθ0 hθπ t (inner_vtxP_u K (be t))
  have hs : 0 < sin (θ + δ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  show supportFn K (be (t + δ)) - 1 ≤ ⟪innerC θ K t - l • v (al θ t), u (be (t + δ))⟫ ↔ _
  rw [hb, lem721_core hsupp hu hv (lem721_inner_v_al_u θ t δ), ellP, le_div_iff₀ hs,
    show armGp θ K t = ⟪vtxP K (be t) - outerC θ K t, v (be t)⟫ from rfl]
  constructor <;> intro H <;> linarith

/-- **Lemma 7.2.1**, the preceding inner `β`-wall: if the arc `(β(t − δ), β(t))` carries no
edge normal and `δ < θ`, then `p(λ) ∈ H^d(t − δ) ⟺ λ ≤ ℓ^-`. -/
theorem lem721_Hd_prev (hδθ : δ < θ) (harc : sigmaK K (Ioo (be (t - δ)) (be t)) = 0)
    (l : ℝ) : rayPt θ K t l ∈ Hd K (t - δ) ↔ l ≤ ellM θ K t δ := by
  have hb : be (t - δ) = be t + -δ := by simp only [be]; ring
  have hlt : be (t - δ) < be t := by rw [hb]; linarith
  have hconst := (lem234_vertex_const hK hne hlt harc).2
  have hsupp : supportFn K (be t + -δ) = ⟪vtxM K (be t), u (be t + -δ)⟫ := by
    rw [hconst, ← hb, inner_vtxP_u]
  obtain ⟨hu, hv⟩ := lem721_coord_be (K := K) hθ0 hθπ t (inner_vtxM_u K (be t))
  have hs : 0 < sin (θ - δ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hn : ⟪v (al θ t), u (be t + -δ)⟫ = sin (θ - δ) := by
    rw [lem721_inner_v_al_u, ← sub_eq_add_neg]
  show supportFn K (be (t - δ)) - 1 ≤ ⟪innerC θ K t - l • v (al θ t), u (be (t - δ))⟫ ↔ _
  rw [hb, lem721_core hsupp hu hv hn, ellM, le_div_iff₀ hs, cos_neg, sin_neg,
    show armGm θ K t = ⟪vtxM K (be t) - outerC θ K t, v (be t)⟫ from rfl]
  constructor <;> intro H <;> linarith

/-- **Lemma 7.2.1**, the next inner `α`-wall: if the arc `(α(t), α(t + δ))` carries no edge
normal, then `p(λ) ∈ H^b(t + δ) ⟺ λ ≤ f^+ − τ + T`. -/
theorem lem721_Hb_next (hδθ : δ < θ) (harc : sigmaK K (Ioo (al θ t) (al θ (t + δ))) = 0)
    (l : ℝ) :
    rayPt θ K t l ∈ Hb θ K (t + δ) ↔ l ≤ armFp θ K t - tan (θ / 2) + tan (δ / 2) := by
  have ha : al θ (t + δ) = al θ t + δ := by simp only [al]; ring
  have hlt : al θ t < al θ (t + δ) := by rw [ha]; linarith
  have hsupp := lem234_supportFn_gap hK hne hlt harc (right_mem_Icc.2 hlt.le)
  rw [ha] at hsupp
  obtain ⟨hu, hv⟩ := lem721_coord_al (K := K) hθ0 hθπ t (inner_vtxP_u K (al θ t))
  have hs : 0 < sin δ := sin_pos_of_pos_of_lt_pi hδ (by linarith)
  show supportFn K (al θ (t + δ)) - 1 ≤ ⟪innerC θ K t - l • v (al θ t), u (al θ (t + δ))⟫ ↔ _
  rw [ha, lem721_core hsupp hu hv (lem721_inner_v_al_u_al θ t δ),
    tan_half_eq_of_sin_ne_zero hs.ne',
    show armFp θ K t = ⟪outerC θ K t - vtxP K (al θ t), v (al θ t)⟫ from rfl]
  rw [show ⟪outerC θ K t - vtxP K (al θ t), v (al θ t)⟫ - tan (θ / 2) + (1 - cos δ) / sin δ =
      (⟪outerC θ K t - vtxP K (al θ t), v (al θ t)⟫ - tan (θ / 2)) * sin δ / sin δ +
        (1 - cos δ) / sin δ by field_simp, ← add_div, le_div_iff₀ hs]
  constructor <;> intro H <;> nlinarith

/-- **Lemma 7.2.1**, the preceding inner `α`-wall: if the arc `(α(t − δ), α(t))` carries no
edge normal, then `p(λ) ∈ H^b(t − δ) ⟺ λ ≥ f^- − τ − T`. -/
theorem lem721_Hb_prev (hδθ : δ < θ) (harc : sigmaK K (Ioo (al θ (t - δ)) (al θ t)) = 0)
    (l : ℝ) :
    rayPt θ K t l ∈ Hb θ K (t - δ) ↔ armFm θ K t - tan (θ / 2) - tan (δ / 2) ≤ l := by
  have ha : al θ (t - δ) = al θ t + -δ := by simp only [al]; ring
  have hlt : al θ (t - δ) < al θ t := by rw [ha]; linarith
  have hconst := (lem234_vertex_const hK hne hlt harc).2
  have hsupp : supportFn K (al θ t + -δ) = ⟪vtxM K (al θ t), u (al θ t + -δ)⟫ := by
    rw [hconst, ← ha, inner_vtxP_u]
  obtain ⟨hu, hv⟩ := lem721_coord_al (K := K) hθ0 hθπ t (inner_vtxM_u K (al θ t))
  have hs : 0 < sin δ := sin_pos_of_pos_of_lt_pi hδ (by linarith)
  show supportFn K (al θ (t - δ)) - 1 ≤ ⟪innerC θ K t - l • v (al θ t), u (al θ (t - δ))⟫ ↔ _
  rw [ha, lem721_core hsupp hu hv (lem721_inner_v_al_u_al θ t (-δ)), cos_neg, sin_neg,
    tan_half_eq_of_sin_ne_zero hs.ne',
    show armFm θ K t = ⟪outerC θ K t - vtxM K (al θ t), v (al θ t)⟫ from rfl]
  rw [show ⟪outerC θ K t - vtxM K (al θ t), v (al θ t)⟫ - tan (θ / 2) - (1 - cos δ) / sin δ =
      ((⟪outerC θ K t - vtxM K (al θ t), v (al θ t)⟫ - tan (θ / 2)) * sin δ - (1 - cos δ)) /
        sin δ by field_simp, div_le_iff₀ hs]
  constructor <;> intro H <;> nlinarith

/-- **Lemma 7.2.1**, in particular: `H^d(t + δ)` cuts from the ray `{p(λ) : λ ≥ 0}` an initial
segment of length `λ^+ = max(0, ℓ^+)`. -/
theorem lem721_segment_next (hδπ : δ < π - θ) (harc : sigmaK K (Ioo (be t) (be (t + δ))) = 0) :
    {l | 0 ≤ l ∧ rayPt θ K t l ∈ Hd K (t + δ)} = Icc 0 (ellP θ K t δ) ∧
      volume {l | 0 ≤ l ∧ rayPt θ K t l ∈ Hd K (t + δ)} =
        ENNReal.ofReal (max 0 (ellP θ K t δ)) := by
  have hset : {l | 0 ≤ l ∧ rayPt θ K t l ∈ Hd K (t + δ)} = Icc 0 (ellP θ K t δ) := by
    ext l
    rw [mem_ofPred_eq, lem721_Hd_next hK hne hθ0 hθπ hδ hδπ harc]
    rfl
  refine ⟨hset, ?_⟩
  rw [hset, Real.volume_Icc, sub_zero]
  rcases le_total 0 (ellP θ K t δ) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.2 h]

/-- **Lemma 7.2.1**, in particular: `H^d(t − δ)` cuts from the ray an initial segment of length
`λ^- = max(0, ℓ^-)`. -/
theorem lem721_segment_prev (hδθ : δ < θ) (harc : sigmaK K (Ioo (be (t - δ)) (be t)) = 0) :
    {l | 0 ≤ l ∧ rayPt θ K t l ∈ Hd K (t - δ)} = Icc 0 (ellM θ K t δ) ∧
      volume {l | 0 ≤ l ∧ rayPt θ K t l ∈ Hd K (t - δ)} =
        ENNReal.ofReal (max 0 (ellM θ K t δ)) := by
  have hset : {l | 0 ≤ l ∧ rayPt θ K t l ∈ Hd K (t - δ)} = Icc 0 (ellM θ K t δ) := by
    ext l
    rw [mem_ofPred_eq, lem721_Hd_prev hK hne hθ0 hθπ hδ hδθ harc]
    rfl
  refine ⟨hset, ?_⟩
  rw [hset, Real.volume_Icc, sub_zero]
  rcases le_total 0 (ellM θ K t δ) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.2 h]

end Main

end AngledSofa.Paper
