import SofaProof.Paper.Ch08_P841
import SofaProof.Acute.Cap
import SofaProof.Acute.Arms

/-!
# Proposition 8.4.1 (Stationary cap): the cap

Fix `0 < ω ≤ θ < π/2`, `ε = θ − ω`, `s = sin θ`, `c = cos θ`, `τ = (1 − c)/s`, and the stationary
arms `f = f_θ`, `g = f_θ(ω − ·)`. **Proposition 8.4.1** says that the outer corner
`y = Z + (f − 1/s) v_α − (g − 1/s) v_β` (8.10) defines an `ω`-cap `K_{θ,ω}` with arms `f, g`,
radii `ρ_α = (g − τ)/s`, `ρ_β = (f − τ)/s` and no end edges.

`Ch08_P841.lean` proves the facts about the boundary curve. This file builds the cap: `cap841K θ ω`
is `P ∩ ⋂_{t ∈ [0, ω]} Q⁺(t)`, where `Q⁺(t)` is the quadrant with outer corner `y(t)` and outer
normals `u_α(t)`, `u_β(t)`.

## Main statements

* `cap841_mem_cα`, `cap841_mem_cβ`, `cap841_mem_Z`: every contact point `c_α(t)`, `c_β(t)` and
  the corner `Z` lie in `K`. This is the convexity argument of the printed proof: along the
  boundary curve the tangent turns monotonically, so the projection on each outward normal
  increases up to the contact and decreases after it (`cap841_mono`).
* `cap841_isCapθ`: `K` is an `ω`-cap (Definition 5.3.1).
* `cap841_supportFn_al`, `cap841_supportFn_be`, `cap841_outerC`: the support values of `K` along
  the turn are those of the curve, so the outer corner of `K` is `y(t)`.
* `cap841_vtx_al`, `cap841_vtx_be`: the contact points of `K` are `c_α(t) = y − f v_α` and
  `c_β(t) = y + g v_β`, except at the two upper segments.
* `cap841_arms`: the arms of `K` are `f` and `g` (`Acute.armFm`, `armFp`, `armGm`, `armGp`).
* `cap841_no_end_edges`: `σ_K({α(0)}) = σ_K({β(ω)}) = 0`.
* `cap841_upper_edges`: the edges at `α(ω)` and `β(0)` are the upper segments through `Z`, of
  length `1/s` each for a partial turn, and a single top edge of length `2/s` for a full turn.
* `cap841_radii_al`, `cap841_radii_be`: `σ_K` has densities `ρ_α`, `ρ_β` on the two arcs of
  normals, in the variable `t`.
* `prop841_cap`: Proposition 8.4.1 as printed, collecting the above; `prop841_cap_full`: the
  full-turn statements (`y(0) = (0, 1)`, `c_α(0) = (c/s, 0)`, the top edge of length `2/s`).
* `cap841_supportData_partial`, `cap841_supportData_full`: the support data of `K` are the
  stationary data `1 + a*`, `1 + b*` (`FnP.AsP`, `FnP.BsP`, `Fn.As`, `Fn.Bs`).

The radii also hold in the derivative form of the printed proof: the contact points of `K` are the
curves `c_α`, `c_β` (`cap841_vtx`), and `c_α' = ρ_α v_α`, `c_β' = ρ_β v_β`
(`prop841_hasDerivAt_cα`, `prop841_hasDerivAt_cβ` in `Ch08_P841.lean`).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Topology MeasureTheory Sofa
open AngledSofa.Acute
open scoped RealInnerProductSpace

/-- The radius `ρ_α(t) = (g(t) − τ)/s` of the `α`-arc. -/
def cap841ρA (θ ω t : ℝ) : ℝ := (prop841f θ (ω - t) - (1 - cos θ) / sin θ) / sin θ

/-- The radius `ρ_β(t) = (f(t) − τ)/s` of the `β`-arc. -/
def cap841ρB (θ t : ℝ) : ℝ := (prop841f θ t - (1 - cos θ) / sin θ) / sin θ

/-- **The stationary cap** `K_{θ,ω} = P ∩ ⋂_{t ∈ [0, ω]} Q⁺(t)`, where `Q⁺(t)` is the quadrant with
outer corner `y(t)` (8.10) and outer normals `u_α(t)`, `u_β(t)`. -/
def cap841K (θ ω : ℝ) : Set ℝ² :=
  Pθ θ ω ∩ ⋂ t ∈ Icc 0 ω, (hpLe (al θ t) ⟪prop841y θ ω (prop841Z θ ω) t, u (al θ t)⟫ ∩
    hpLe (be t) ⟪prop841y θ ω (prop841Z θ ω) t, u (be t)⟫)

theorem cap841_mem_iff {θ ω : ℝ} {p : ℝ²} : p ∈ cap841K θ ω ↔ p ∈ Pθ θ ω ∧ ∀ t ∈ Icc 0 ω,
    ⟪p, u (al θ t)⟫ ≤ ⟪prop841y θ ω (prop841Z θ ω) t, u (al θ t)⟫ ∧
    ⟪p, u (be t)⟫ ≤ ⟪prop841y θ ω (prop841Z θ ω) t, u (be t)⟫ := by
  simp only [cap841K, mem_inter_iff, mem_iInter₂, hpLe, mem_ofPred_eq]

/-! ## Monotone projections along a curve with turning tangent -/

/-- If `c' = r v_ψ` with `r ⟪v_ψ, w⟫ ≥ 0` on `[a, b]`, then `⟪c, w⟫` increases on `[a, b]`. -/
theorem cap841_mono {c : ℝ → ℝ²} {r ψ : ℝ → ℝ} {a b : ℝ} (w : ℝ²) (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt c (r t • v (ψ t)) t)
    (hw : ∀ t ∈ Icc a b, 0 ≤ r t * ⟪v (ψ t), w⟫) : ⟪c a, w⟫ ≤ ⟪c b, w⟫ := by
  have hg : ∀ t ∈ Icc a b, HasDerivAt (fun t => ⟪c t, w⟫) (r t * ⟪v (ψ t), w⟫) t := by
    intro t ht
    have h := (hd t ht).inner ℝ (hasDerivAt_const t w)
    simpa [real_inner_smul_left] using h
  have hmono : MonotoneOn (fun t => ⟪c t, w⟫) (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hw t (interior_subset ht))
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-! ## Elementary facts -/

variable {θ ω : ℝ}

theorem cap841_sin_pos (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω ≤ θ) : 0 < sin θ :=
  sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])

theorem cap841_cos_pos (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω ≤ θ) : 0 < cos θ :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ⟩

theorem cap841_ρA_pos (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω ≤ θ) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    0 < cap841ρA θ ω t :=
  (prop841_radii_pos (by linarith) hθ ht).2.2.2.1

theorem cap841_ρB_pos (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω ≤ θ) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    0 < cap841ρB θ t :=
  (prop841_radii_pos (by linarith) hθ ht).2.2.2.2

theorem cap841_dα (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω ≤ θ) (t : ℝ) :
    HasDerivAt (prop841cα θ ω (prop841Z θ ω)) (cap841ρA θ ω t • v (al θ t)) t :=
  prop841_hasDerivAt_cα (cap841_sin_pos hθ hω0 hωθ).ne' (cap841_cos_pos hθ hω0 hωθ).ne' _ t

theorem cap841_dβ (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω ≤ θ) (t : ℝ) :
    HasDerivAt (prop841cβ θ ω (prop841Z θ ω)) (cap841ρB θ t • v (be t)) t :=
  prop841_hasDerivAt_cβ (cap841_sin_pos hθ hω0 hωθ).ne' (cap841_cos_pos hθ hω0 hωθ).ne' _ t

theorem cap841_Z1 : prop841Z θ ω 1 = 1 := by
  unfold prop841Z; split_ifs <;> simp

/-- `Z · n_ε = 1`, where `n_ε = u_{α(ω)}`. -/
theorem cap841_Zn (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω ≤ θ) :
    ⟪prop841Z θ ω, u (al θ ω)⟫ = 1 := by
  rw [inner_u_al]
  unfold prop841Z
  split_ifs with h
  · simp
    set x := (θ - ω) / 2 with hx
    have h2 : θ - ω = 2 * x := by rw [hx]; ring
    have hcx : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    rw [h2, sin_two_mul, cos_two_mul, tan_eq_sin_div_cos]
    field_simp
    nlinarith [sin_sq_add_cos_sq x]
  · have : θ - ω = 0 := by linarith [not_lt.1 h]
    simp [this]

/-- `y(ω) · u_α(ω) = 1`. -/
theorem cap841_hA_end (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω ≤ θ) :
    ⟪prop841y θ ω (prop841Z θ ω) ω, u (al θ ω)⟫ = 1 := by
  rw [(prop841_inner_y (prop841Z θ ω) ω).1, sub_self,
    prop841f_zero (cap841_cos_pos hθ hω0 hωθ).ne', sub_self, zero_mul, add_zero,
    cap841_Zn hθ hω0 hωθ]

/-- `y(0) · u_β(0) = 1`. -/
theorem cap841_hB_zero (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω ≤ θ) :
    ⟪prop841y θ ω (prop841Z θ ω) 0, u (be 0)⟫ = 1 := by
  rw [(prop841_inner_y (prop841Z θ ω) 0).2, prop841f_zero (cap841_cos_pos hθ hω0 hωθ).ne',
    sub_self, zero_mul, add_zero, inner_u_be_zero, cap841_Z1]

/-- `c_α(0)` lies on the floor, and `c_α(0) · n_ε ≥ 0`. -/
theorem cap841_cα_zero (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω ≤ θ) :
    prop841cα θ ω (prop841Z θ ω) 0 1 = 0 ∧ 0 ≤ ⟪prop841cα θ ω (prop841Z θ ω) 0, u (al θ ω)⟫ := by
  have hs := cap841_sin_pos hθ hω0 hωθ
  have hc := cap841_cos_pos hθ hω0 hωθ
  have h1 : prop841cα θ ω (prop841Z θ ω) 0 1 = 0 := by
    rw [prop841_cα_zero hs.ne' hc.ne', cap841_Z1]; simp
  refine ⟨h1, ?_⟩
  rw [inner_u_al, h1, zero_mul, add_zero]
  rcases lt_or_eq_of_le hωθ with h | h
  · exact mul_nonneg (prop841_cα_zero_partial (by linarith) hθ hω0 h).1.le
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]))
  · rw [h, sub_self, sin_zero, mul_zero]

/-! ## Signs of `⟪v_ψ, u_φ⟫ = sin(φ − ψ)` along the turn -/

theorem cap841_sin_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π) : 0 ≤ sin x :=
  sin_nonneg_of_nonneg_of_le_pi h0 h1

theorem cap841_vα_uα (s t : ℝ) : ⟪v (al θ s), u (al θ t)⟫ = sin (t - s) := by
  rw [inner_v_u_eq_sin, al_sub_al]

theorem cap841_vα_uβ (s t : ℝ) : ⟪v (al θ s), u (be t)⟫ = sin (t - s + θ) := by
  rw [inner_v_u_eq_sin]; congr 1; simp only [al, be]; ring

theorem cap841_vβ_uβ (s t : ℝ) : ⟪v (be s), u (be t)⟫ = sin (t - s) := by
  rw [inner_v_u_eq_sin]; congr 1; simp only [be]; ring

theorem cap841_vβ_uα (s t : ℝ) : ⟪v (be s), u (al θ t)⟫ = sin (t - s - θ) := by
  rw [inner_v_u_eq_sin]; congr 1; simp only [al, be]; ring

theorem cap841_vα_e2 (s : ℝ) : ⟪v (al θ s), u (be 0)⟫ = sin (θ - s) := by
  rw [cap841_vα_uβ]; congr 1; ring

/-! ## The contact points lie in `K` -/

section mem

variable (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω ≤ θ)
include hθ hω0 hωθ

/-- Same arc: `c_α(t') · u_α(t) ≤ c_α(t) · u_α(t) = y(t) · u_α(t)`. -/
theorem cap841_αα {t' t : ℝ} (ht' : t' ∈ Icc 0 ω) (ht : t ∈ Icc 0 ω) :
    ⟪prop841cα θ ω (prop841Z θ ω) t', u (al θ t)⟫ ≤
      ⟪prop841y θ ω (prop841Z θ ω) t, u (al θ t)⟫ := by
  rw [← (prop841_arms (prop841Z θ ω) t).1]
  rcases le_total t' t with h | h
  · refine cap841_mono (r := cap841ρA θ ω) (ψ := al θ) _ h
      (fun s _ => cap841_dα hθ hω0 hωθ s) fun s hs => ?_
    refine mul_nonneg (cap841_ρA_pos hθ hω0 hωθ ⟨by linarith [hs.1, ht'.1], by linarith [hs.2,
      ht.2]⟩).le ?_
    rw [cap841_vα_uα]; exact cap841_sin_nonneg (by linarith [hs.2]) (by linarith [hs.1, ht'.1,
      ht.2, pi_pos])
  · have := cap841_mono (r := cap841ρA θ ω) (ψ := al θ) (-u (al θ t)) h
      (fun s _ => cap841_dα hθ hω0 hωθ s) fun s hs => by
        refine mul_nonneg (cap841_ρA_pos hθ hω0 hωθ ⟨by linarith [hs.1, ht.1], by linarith [hs.2,
          ht'.2]⟩).le ?_
        rw [inner_neg_right, cap841_vα_uα, neg_nonneg]
        exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hs.1])
          (by linarith [hs.2, ht.1, ht'.2, pi_pos])
    rw [inner_neg_right, inner_neg_right] at this
    linarith

/-- Same arc: `c_β(t') · u_β(t) ≤ y(t) · u_β(t)`. -/
theorem cap841_ββ {t' t : ℝ} (ht' : t' ∈ Icc 0 ω) (ht : t ∈ Icc 0 ω) :
    ⟪prop841cβ θ ω (prop841Z θ ω) t', u (be t)⟫ ≤
      ⟪prop841y θ ω (prop841Z θ ω) t, u (be t)⟫ := by
  rw [← (prop841_arms (prop841Z θ ω) t).2.2.1]
  rcases le_total t' t with h | h
  · refine cap841_mono (r := cap841ρB θ) (ψ := be) _ h
      (fun s _ => cap841_dβ hθ hω0 hωθ s) fun s hs => ?_
    refine mul_nonneg (cap841_ρB_pos hθ hω0 hωθ ⟨by linarith [hs.1, ht'.1], by linarith [hs.2,
      ht.2]⟩).le ?_
    rw [cap841_vβ_uβ]; exact cap841_sin_nonneg (by linarith [hs.2]) (by linarith [hs.1, ht'.1,
      ht.2, pi_pos])
  · have := cap841_mono (r := cap841ρB θ) (ψ := be) (-u (be t)) h
      (fun s _ => cap841_dβ hθ hω0 hωθ s) fun s hs => by
        refine mul_nonneg (cap841_ρB_pos hθ hω0 hωθ ⟨by linarith [hs.1, ht.1], by linarith [hs.2,
          ht'.2]⟩).le ?_
        rw [inner_neg_right, cap841_vβ_uβ, neg_nonneg]
        exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hs.1])
          (by linarith [hs.2, ht.1, ht'.2, pi_pos])
    rw [inner_neg_right, inner_neg_right] at this
    linarith

/-- From the `α`-arc over the upper segment to `Z`: `c_α(t') · u_β(t) ≤ Z · u_β(t)`. -/
theorem cap841_αZ {t' t : ℝ} (ht' : t' ∈ Icc 0 ω) (ht : t ∈ Icc 0 ω) :
    ⟪prop841cα θ ω (prop841Z θ ω) t', u (be t)⟫ ≤ ⟪prop841Z θ ω, u (be t)⟫ := by
  have hs := cap841_sin_pos hθ hω0 hωθ
  have h1 := cap841_mono (r := cap841ρA θ ω) (ψ := al θ) (u (be t)) ht'.2
    (fun s _ => cap841_dα hθ hω0 hωθ s) fun s hs' => by
      refine mul_nonneg (cap841_ρA_pos hθ hω0 hωθ ⟨by linarith [hs'.1, ht'.1], hs'.2⟩).le ?_
      rw [cap841_vα_uβ]
      exact cap841_sin_nonneg (by linarith [hs'.2, ht.1]) (by linarith [hs'.1, ht'.1, ht.2,
        pi_pos])
  rw [(prop841_cα_end (cap841_cos_pos hθ hω0 hωθ).ne' _).1, inner_sub_left,
    real_inner_smul_left, cap841_vα_uβ] at h1
  have h2 : 0 ≤ 1 / sin θ * sin (t - ω + θ) :=
    mul_nonneg (by positivity) (cap841_sin_nonneg (by linarith [ht.1]) (by linarith [ht.2,
      pi_pos]))
  linarith

/-- From `Z` over the upper segment to the `β`-arc: `Z · u_β(t) ≤ y(t) · u_β(t)`. -/
theorem cap841_Zβ {t : ℝ} (ht : t ∈ Icc 0 ω) :
    ⟪prop841Z θ ω, u (be t)⟫ ≤ ⟪prop841y θ ω (prop841Z θ ω) t, u (be t)⟫ := by
  have hs := cap841_sin_pos hθ hω0 hωθ
  rw [← (prop841_arms (prop841Z θ ω) t).2.2.1]
  have h1 := cap841_mono (r := cap841ρB θ) (ψ := be) (u (be t)) ht.1
    (fun s _ => cap841_dβ hθ hω0 hωθ s) fun s hs' => by
      refine mul_nonneg (cap841_ρB_pos hθ hω0 hωθ ⟨hs'.1, by linarith [hs'.2, ht.2]⟩).le ?_
      rw [cap841_vβ_uβ]
      exact cap841_sin_nonneg (by linarith [hs'.2]) (by linarith [hs'.1, ht.2, pi_pos])
  rw [(prop841_cβ_zero (cap841_cos_pos hθ hω0 hωθ).ne' _).1, inner_add_left,
    real_inner_smul_left, cap841_vβ_uβ, sub_zero] at h1
  have h2 : 0 ≤ 1 / sin θ * sin t :=
    mul_nonneg (by positivity) (cap841_sin_nonneg ht.1 (by linarith [ht.2, pi_pos]))
  linarith

/-- From the `α`-arc to `Z`: `Z · u_α(t) ≤ y(t) · u_α(t)`. -/
theorem cap841_Zα {t : ℝ} (ht : t ∈ Icc 0 ω) :
    ⟪prop841Z θ ω, u (al θ t)⟫ ≤ ⟪prop841y θ ω (prop841Z θ ω) t, u (al θ t)⟫ := by
  have hs := cap841_sin_pos hθ hω0 hωθ
  rw [← (prop841_arms (prop841Z θ ω) t).1]
  have h1 := cap841_mono (r := cap841ρA θ ω) (ψ := al θ) (-u (al θ t)) ht.2
    (fun s _ => cap841_dα hθ hω0 hωθ s) fun s hs' => by
      refine mul_nonneg (cap841_ρA_pos hθ hω0 hωθ ⟨by linarith [hs'.1, ht.1], hs'.2⟩).le ?_
      rw [inner_neg_right, cap841_vα_uα, neg_nonneg]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hs'.1])
        (by linarith [hs'.2, ht.1, pi_pos])
  rw [inner_neg_right, inner_neg_right,
    (prop841_cα_end (cap841_cos_pos hθ hω0 hωθ).ne' _).1, inner_sub_left,
    real_inner_smul_left, cap841_vα_uα] at h1
  have h2 : 1 / sin θ * sin (t - ω) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1, pi_pos]))
  linarith

/-- From `Z` to the `β`-arc: `c_β(t') · u_α(t) ≤ Z · u_α(t)`. -/
theorem cap841_βZ {t' t : ℝ} (ht' : t' ∈ Icc 0 ω) (ht : t ∈ Icc 0 ω) :
    ⟪prop841cβ θ ω (prop841Z θ ω) t', u (al θ t)⟫ ≤ ⟪prop841Z θ ω, u (al θ t)⟫ := by
  have hs := cap841_sin_pos hθ hω0 hωθ
  have h1 := cap841_mono (r := cap841ρB θ) (ψ := be) (-u (al θ t)) ht'.1
    (fun s _ => cap841_dβ hθ hω0 hωθ s) fun s hs' => by
      refine mul_nonneg (cap841_ρB_pos hθ hω0 hωθ ⟨hs'.1, by linarith [hs'.2, ht'.2]⟩).le ?_
      rw [inner_neg_right, cap841_vβ_uα, neg_nonneg]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hs'.1, ht.2])
        (by linarith [hs'.2, ht'.2, ht.1, pi_pos])
  rw [inner_neg_right, inner_neg_right,
    (prop841_cβ_zero (cap841_cos_pos hθ hω0 hωθ).ne' _).1, inner_add_left,
    real_inner_smul_left, cap841_vβ_uα] at h1
  have h2 : 1 / sin θ * sin (t - 0 - θ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1, pi_pos]))
  linarith

/-- The lower bounds of `P` along the `α`-arc: `c_α(t) · e₂ ≥ 0` and `c_α(t) · n_ε ≥ 0`. -/
theorem cap841_α_lower {t : ℝ} (ht : t ∈ Icc 0 ω) :
    0 ≤ prop841cα θ ω (prop841Z θ ω) t 1 ∧ 0 ≤ ⟪prop841cα θ ω (prop841Z θ ω) t, u (al θ ω)⟫ := by
  obtain ⟨h0, h0'⟩ := cap841_cα_zero hθ hω0 hωθ
  constructor
  · have h1 := cap841_mono (r := cap841ρA θ ω) (ψ := al θ) (u (be 0)) ht.1
      (fun s _ => cap841_dα hθ hω0 hωθ s) fun s hs' => by
        refine mul_nonneg (cap841_ρA_pos hθ hω0 hωθ ⟨hs'.1, by linarith [hs'.2, ht.2]⟩).le ?_
        rw [cap841_vα_e2]
        exact cap841_sin_nonneg (by linarith [hs'.2, ht.2]) (by linarith [hs'.1, pi_pos])
    rw [inner_u_be_zero, inner_u_be_zero, h0] at h1
    exact h1
  · have h1 := cap841_mono (r := cap841ρA θ ω) (ψ := al θ) (u (al θ ω)) ht.1
      (fun s _ => cap841_dα hθ hω0 hωθ s) fun s hs' => by
        refine mul_nonneg (cap841_ρA_pos hθ hω0 hωθ ⟨hs'.1, by linarith [hs'.2, ht.2]⟩).le ?_
        rw [cap841_vα_uα]
        exact cap841_sin_nonneg (by linarith [hs'.2, ht.2]) (by linarith [hs'.1, pi_pos])
    linarith

/-- The reflection identities: `c_β(ω − t) · e₂ = c_α(t) · n_ε` and
`c_β(ω − t) · n_ε = c_α(t) · e₂`. -/
theorem cap841_reflect_coords (t : ℝ) :
    prop841cβ θ ω (prop841Z θ ω) (ω - t) 1 = ⟪prop841cα θ ω (prop841Z θ ω) t, u (al θ ω)⟫ ∧
    ⟪prop841cβ θ ω (prop841Z θ ω) (ω - t), u (al θ ω)⟫ = prop841cα θ ω (prop841Z θ ω) t 1 := by
  have hZn := cap841_Zn hθ hω0 hωθ
  have hZ1 : prop841Z θ ω 1 = 1 := cap841_Z1
  rw [inner_u_al] at hZn
  rw [(prop841_reflect (prop841Z θ ω) t).2, inner_u_al, inner_u_al]
  constructor
  · simp only [PiLp.add_apply, PiLp.sub_apply, prop841ρ]
    simp
    linarith
  · simp only [PiLp.add_apply, PiLp.sub_apply, prop841ρ]
    simp
    linear_combination hZn + (prop841cα θ ω (prop841Z θ ω) t 1 - prop841Z θ ω 1) *
      sin_sq_add_cos_sq (θ - ω) - hZ1

theorem cap841_mem_cα {t : ℝ} (ht : t ∈ Icc 0 ω) :
    prop841cα θ ω (prop841Z θ ω) t ∈ cap841K θ ω := by
  obtain ⟨hl1, hl2⟩ := cap841_α_lower hθ hω0 hωθ ht
  refine cap841_mem_iff.2 ⟨⟨⟨hl1, ?_⟩, hl2, ?_⟩, fun t' ht' => ⟨cap841_αα hθ hω0 hωθ ht ht',
    (cap841_αZ hθ hω0 hωθ ht ht').trans (cap841_Zβ hθ hω0 hωθ ht')⟩⟩
  · have := cap841_αZ hθ hω0 hωθ ht ⟨le_rfl, hω0.le⟩
    rwa [inner_u_be_zero, inner_u_be_zero, cap841_Z1] at this
  · have := cap841_αα hθ hω0 hωθ ht ⟨hω0.le, le_rfl⟩
    rwa [cap841_hA_end hθ hω0 hωθ] at this

theorem cap841_mem_cβ {t : ℝ} (ht : t ∈ Icc 0 ω) :
    prop841cβ θ ω (prop841Z θ ω) t ∈ cap841K θ ω := by
  have hrt : ω - t ∈ Icc 0 ω := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨hl1, hl2⟩ := cap841_α_lower hθ hω0 hωθ hrt
  obtain ⟨hr1, hr2⟩ := cap841_reflect_coords hθ hω0 hωθ (ω - t)
  rw [sub_sub_cancel] at hr1 hr2
  refine cap841_mem_iff.2 ⟨⟨⟨hr1 ▸ hl2, ?_⟩, hr2 ▸ hl1, ?_⟩, fun t' ht' =>
    ⟨(cap841_βZ hθ hω0 hωθ ht ht').trans (cap841_Zα hθ hω0 hωθ ht'),
      cap841_ββ hθ hω0 hωθ ht ht'⟩⟩
  · have := cap841_ββ hθ hω0 hωθ ht ⟨le_rfl, hω0.le⟩
    rwa [inner_u_be_zero, cap841_hB_zero hθ hω0 hωθ] at this
  · have := cap841_βZ hθ hω0 hωθ ht ⟨hω0.le, le_rfl⟩
    rwa [cap841_Zn hθ hω0 hωθ] at this

theorem cap841_mem_Z : prop841Z θ ω ∈ cap841K θ ω := by
  have hZn := cap841_Zn hθ hω0 hωθ
  have hZ1 : prop841Z θ ω 1 = 1 := cap841_Z1
  exact cap841_mem_iff.2 ⟨⟨⟨by rw [hZ1]; norm_num, hZ1.le⟩, by rw [hZn]; norm_num, hZn.le⟩,
    fun t ht => ⟨cap841_Zα hθ hω0 hωθ ht, cap841_Zβ hθ hω0 hωθ ht⟩⟩

end mem

/-! ## `K` is an `ω`-cap -/

section cap

variable (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω ≤ θ)
include hθ hω0 hωθ

theorem cap841_isCompact : IsCompact (cap841K θ ω) := by
  have hs := cap841_sin_pos hθ hω0 hωθ
  have hsω : 0 < sin ω := sin_pos_of_pos_of_lt_pi hω0 (by linarith [pi_pos])
  have hcω : 0 < cos ω := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hc := cap841_cos_pos hθ hω0 hωθ
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_Pθ θ ω).inter (isClosed_biInter fun t _ =>
      (isClosed_hpLe _ _).inter (isClosed_hpLe _ _))
  · set A := ⟪prop841y θ ω (prop841Z θ ω) 0, u (al θ 0)⟫
    set B := ⟪prop841y θ ω (prop841Z θ ω) ω, u (be ω)⟫
    rw [isBounded_iff_forall_norm_le]
    refine ⟨|A| / sin θ + |B| / sin ω + 1, fun p hp => ?_⟩
    obtain ⟨⟨⟨h1, h2⟩, -, -⟩, hcon⟩ := cap841_mem_iff.1 hp
    have hA := (hcon 0 ⟨le_rfl, hω0.le⟩).1
    have hB := (hcon ω ⟨hω0.le, le_rfl⟩).2
    rw [inner_u_al_zero] at hA
    rw [inner_u_be] at hB
    have hp0 : p 0 ≤ |A| / sin θ := by
      rw [le_div_iff₀ hs]; nlinarith [le_abs_self A]
    have hp0' : -p 0 ≤ |B| / sin ω := by
      rw [le_div_iff₀ hsω]; nlinarith [le_abs_self B]
    have hX : |p 0| ≤ |A| / sin θ + |B| / sin ω := by
      have := div_nonneg (abs_nonneg A) hs.le
      have := div_nonneg (abs_nonneg B) hsω.le
      rw [abs_le]; constructor <;> linarith
    have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have h1' : |p 1| ≤ 1 := abs_le.2 ⟨by linarith, h2⟩
    have key : ‖p‖ ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
      rw [hn]; nlinarith [sq_abs (p 0), sq_abs (p 1), abs_nonneg (p 0), abs_nonneg (p 1)]
    nlinarith [norm_nonneg p, abs_nonneg (p 0), abs_nonneg (p 1)]

theorem cap841_nonempty : (cap841K θ ω).Nonempty := ⟨_, cap841_mem_Z hθ hω0 hωθ⟩

theorem cap841_supportFn_eq {φ c : ℝ} {p : ℝ²} (hp : p ∈ cap841K θ ω) (hpc : ⟪p, u φ⟫ = c)
    (hle : ∀ q ∈ cap841K θ ω, ⟪q, u φ⟫ ≤ c) : supportFn (cap841K θ ω) φ = c :=
  le_antisymm ((supportFn_le_iff (cap841_isCompact hθ hω0 hωθ) ⟨p, hp⟩ φ c).2 hle)
    (hpc ▸ le_supportFn (cap841_isCompact hθ hω0 hωθ) hp φ)

/-- The support values of `K` along the `α`-arc are those of the curve: `h_K(α(t)) = y(t) · u_α`. -/
theorem cap841_supportFn_al {t : ℝ} (ht : t ∈ Icc 0 ω) :
    supportFn (cap841K θ ω) (al θ t) = ⟪prop841y θ ω (prop841Z θ ω) t, u (al θ t)⟫ :=
  cap841_supportFn_eq hθ hω0 hωθ (cap841_mem_cα hθ hω0 hωθ ht) (prop841_arms _ t).1
    fun _ hq => ((cap841_mem_iff.1 hq).2 t ht).1

/-- The support values of `K` along the `β`-arc: `h_K(β(t)) = y(t) · u_β`. -/
theorem cap841_supportFn_be {t : ℝ} (ht : t ∈ Icc 0 ω) :
    supportFn (cap841K θ ω) (be t) = ⟪prop841y θ ω (prop841Z θ ω) t, u (be t)⟫ :=
  cap841_supportFn_eq hθ hω0 hωθ (cap841_mem_cβ hθ hω0 hωθ ht) (prop841_arms _ t).2.2.1
    fun _ hq => ((cap841_mem_iff.1 hq).2 t ht).2

theorem cap841_supportFn_top : supportFn (cap841K θ ω) (π / 2) = 1 :=
  cap841_supportFn_eq hθ hω0 hωθ (cap841_mem_Z hθ hω0 hωθ)
    (by rw [inner_u_pi_div_two, cap841_Z1])
    fun _ hq => by rw [inner_u_pi_div_two]; exact (cap841_mem_iff.1 hq).1.1.2

theorem cap841_supportFn_end : supportFn (cap841K θ ω) (al θ ω) = 1 :=
  cap841_supportFn_eq hθ hω0 hωθ (cap841_mem_Z hθ hω0 hωθ) (cap841_Zn hθ hω0 hωθ)
    fun _ hq => (cap841_mem_iff.1 hq).1.2.2

/-- **`K` is an `ω`-cap** (Definition 5.3.1). -/
theorem cap841_isCapθ : IsCapθ θ ω (cap841K θ ω) := by
  have hK := cap841_isCompact hθ hω0 hωθ
  refine (isCapθ_iff ⟨by linarith, hθ.le, hω0, hωθ⟩).2 ⟨?_, hK, cap841_nonempty hθ hω0 hωθ,
    inter_subset_left, cap841_supportFn_top hθ hω0 hωθ, cap841_supportFn_end hθ hω0 hωθ, ?_⟩
  · exact (convex_Pθ θ ω).inter (convex_iInter₂ fun t _ =>
      (convex_hpLe _ _).inter (convex_hpLe _ _))
  · ext p
    constructor
    · intro hp
      exact ⟨(cap841_mem_iff.1 hp).1, mem_iInter₂.2 fun φ _ => le_supportFn hK hp φ⟩
    · rintro ⟨hP, hJ⟩
      refine cap841_mem_iff.2 ⟨hP, fun t ht => ⟨?_, ?_⟩⟩
      · have := mem_iInter₂.1 hJ (al θ t) (Or.inl ⟨t, ht, rfl⟩)
        rwa [hpLe, mem_ofPred_eq, cap841_supportFn_al hθ hω0 hωθ ht] at this
      · have := mem_iInter₂.1 hJ (be t) (Or.inr ⟨t, ht, rfl⟩)
        rwa [hpLe, mem_ofPred_eq, cap841_supportFn_be hθ hω0 hωθ ht] at this

/-- The outer corner of `K` is `y(t)` (8.10). -/
theorem cap841_outerC {t : ℝ} (ht : t ∈ Icc 0 ω) :
    outerC θ (cap841K θ ω) t = prop841y θ ω (prop841Z θ ω) t := by
  have hs := (cap841_sin_pos hθ hω0 hωθ).ne'
  refine eq_of_inner_u_al_u_be (t := t) hs ?_ ?_
  · rw [outerC_eq_cornerAt, inner_cornerAt_u_al hs, cap841_supportFn_al hθ hω0 hωθ ht]
  · rw [outerC_eq_cornerAt, inner_cornerAt_u_be hs, cap841_supportFn_be hθ hω0 hωθ ht]

end cap

/-! ## Vertices from one-sided derivatives of the support function -/

theorem cap841_vtxP_of {K : Set ℝ²} (hK : IsCompact K) (hne : K.Nonempty) {H : ℝ → ℝ}
    {φ b : ℝ} {p : ℝ²} (hφb : φ < b) (hEq : ∀ ψ ∈ Icc φ b, supportFn K ψ = H ψ)
    (hH : HasDerivAt H ⟪p, v φ⟫ φ) (hp : ⟪p, u φ⟫ = supportFn K φ) : vtxP K φ = p := by
  have h1 := hasDerivWithinAt_supportFn_Ioi hK hne φ
  have h2 : HasDerivWithinAt (supportFn K) ⟪p, v φ⟫ (Ioi φ) φ := by
    refine hH.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hEq φ ⟨le_rfl, hφb.le⟩)
    filter_upwards [Ioo_mem_nhdsGT hφb] with ψ hψ using hEq ψ ⟨hψ.1.le, hψ.2.le⟩
  have he := (uniqueDiffWithinAt_Ioi φ).eq_deriv _ h1 h2
  rw [vtxP, he, ← hp]
  exact (decomp_u_v φ p).symm

theorem cap841_vtxM_of {K : Set ℝ²} (hK : IsCompact K) (hne : K.Nonempty) {H : ℝ → ℝ}
    {φ a : ℝ} {p : ℝ²} (haφ : a < φ) (hEq : ∀ ψ ∈ Icc a φ, supportFn K ψ = H ψ)
    (hH : HasDerivAt H ⟪p, v φ⟫ φ) (hp : ⟪p, u φ⟫ = supportFn K φ) : vtxM K φ = p := by
  have h1 := hasDerivWithinAt_supportFn_Iio hK hne φ
  have h2 : HasDerivWithinAt (supportFn K) ⟪p, v φ⟫ (Iio φ) φ := by
    refine hH.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hEq φ ⟨haφ.le, le_rfl⟩)
    filter_upwards [Ioo_mem_nhdsLT haφ] with ψ hψ using hEq ψ ⟨hψ.1.le, hψ.2.le⟩
  have he := (uniqueDiffWithinAt_Iio φ).eq_deriv _ h1 h2
  rw [vtxM, he, ← hp]
  exact (decomp_u_v φ p).symm

/-- The support function of `K` along the `α`-arc, as a function of the normal angle. -/
def cap841Hα (θ ω ψ : ℝ) : ℝ := ⟪prop841y θ ω (prop841Z θ ω) (ψ - (π / 2 - θ)), u ψ⟫

/-- The support function of `K` along the `β`-arc, as a function of the normal angle. -/
def cap841Hβ (θ ω ψ : ℝ) : ℝ := ⟪prop841y θ ω (prop841Z θ ω) (ψ - π / 2), u ψ⟫

section vtx

variable (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω ≤ θ)
include hθ hω0 hωθ

theorem cap841_hasDerivAt_Hα (t : ℝ) :
    HasDerivAt (cap841Hα θ ω) ⟪prop841cα θ ω (prop841Z θ ω) t, v (al θ t)⟫ (al θ t) := by
  have hs := (cap841_sin_pos hθ hω0 hωθ).ne'
  have hc := (cap841_cos_pos hθ hω0 hωθ).ne'
  have hy := prop841_hasDerivAt_y (ω := ω) hs hc (prop841Z θ ω) t
  have e : al θ t - (π / 2 - θ) = t := by simp only [al]; ring
  rw [← e] at hy
  have h := (hy.comp_sub_const (al θ t) (π / 2 - θ)).inner ℝ (hasDerivAt_u (al θ t))
  rw [e] at h
  refine h.congr_deriv ?_
  simp only [prop841cα, inner_add_left, real_inner_smul_left, inner_v_u,
    inner_v_be_u_al, real_inner_comm (v (al θ t))]
  field_simp
  rw [inner_sub_right, real_inner_smul_right, inner_v_v]
  ring

theorem cap841_hasDerivAt_Hβ (t : ℝ) :
    HasDerivAt (cap841Hβ θ ω) ⟪prop841cβ θ ω (prop841Z θ ω) t, v (be t)⟫ (be t) := by
  have hs := (cap841_sin_pos hθ hω0 hωθ).ne'
  have hc := (cap841_cos_pos hθ hω0 hωθ).ne'
  have hy := prop841_hasDerivAt_y (ω := ω) hs hc (prop841Z θ ω) t
  have e : be t - π / 2 = t := by simp only [be]; ring
  rw [← e] at hy
  have h := (hy.comp_sub_const (be t) (π / 2)).inner ℝ (hasDerivAt_u (be t))
  rw [e] at h
  refine h.congr_deriv ?_
  simp only [prop841cβ, inner_add_left, real_inner_smul_left, inner_v_u,
    inner_v_al_u_be, real_inner_comm (v (be t))]
  field_simp
  rw [inner_add_right, real_inner_smul_right, inner_v_v]
  ring

theorem cap841_supportFn_Hα {ψ : ℝ} (hψ : ψ ∈ Icc (al θ 0) (al θ ω)) :
    supportFn (cap841K θ ω) ψ = cap841Hα θ ω ψ := by
  have e : al θ (ψ - (π / 2 - θ)) = ψ := by simp only [al]; ring
  have ht : ψ - (π / 2 - θ) ∈ Icc 0 ω := by
    simp only [al] at hψ; constructor <;> linarith [hψ.1, hψ.2]
  have := cap841_supportFn_al hθ hω0 hωθ ht
  rw [e] at this
  exact this

theorem cap841_supportFn_Hβ {ψ : ℝ} (hψ : ψ ∈ Icc (be 0) (be ω)) :
    supportFn (cap841K θ ω) ψ = cap841Hβ θ ω ψ := by
  have e : be (ψ - π / 2) = ψ := by simp only [be]; ring
  have ht : ψ - π / 2 ∈ Icc 0 ω := by
    simp only [be] at hψ; constructor <;> linarith [hψ.1, hψ.2]
  have := cap841_supportFn_be hθ hω0 hωθ ht
  rw [e] at this
  exact this

theorem cap841_vtxP_al {t : ℝ} (ht : t ∈ Ico 0 ω) :
    vtxP (cap841K θ ω) (al θ t) = prop841cα θ ω (prop841Z θ ω) t := by
  have ht' : t ∈ Icc 0 ω := Ico_subset_Icc_self ht
  refine cap841_vtxP_of (cap841_isCompact hθ hω0 hωθ) (cap841_nonempty hθ hω0 hωθ)
    (H := cap841Hα θ ω) (b := al θ ω) (by simp only [al]; linarith [ht.2])
    (fun ψ hψ => cap841_supportFn_Hα hθ hω0 hωθ ⟨le_trans (by simp only [al]; linarith [ht.1])
      hψ.1, hψ.2⟩) (cap841_hasDerivAt_Hα hθ hω0 hωθ t) ?_
  rw [cap841_supportFn_al hθ hω0 hωθ ht', (prop841_arms _ t).1]

theorem cap841_vtxM_al {t : ℝ} (ht : t ∈ Ioc 0 ω) :
    vtxM (cap841K θ ω) (al θ t) = prop841cα θ ω (prop841Z θ ω) t := by
  have ht' : t ∈ Icc 0 ω := Ioc_subset_Icc_self ht
  refine cap841_vtxM_of (cap841_isCompact hθ hω0 hωθ) (cap841_nonempty hθ hω0 hωθ)
    (H := cap841Hα θ ω) (a := al θ 0) (by simp only [al]; linarith [ht.1])
    (fun ψ hψ => cap841_supportFn_Hα hθ hω0 hωθ ⟨hψ.1, le_trans hψ.2
      (by simp only [al]; linarith [ht.2])⟩) (cap841_hasDerivAt_Hα hθ hω0 hωθ t) ?_
  rw [cap841_supportFn_al hθ hω0 hωθ ht', (prop841_arms _ t).1]

theorem cap841_vtxP_be {t : ℝ} (ht : t ∈ Ico 0 ω) :
    vtxP (cap841K θ ω) (be t) = prop841cβ θ ω (prop841Z θ ω) t := by
  have ht' : t ∈ Icc 0 ω := Ico_subset_Icc_self ht
  refine cap841_vtxP_of (cap841_isCompact hθ hω0 hωθ) (cap841_nonempty hθ hω0 hωθ)
    (H := cap841Hβ θ ω) (b := be ω) (by simp only [be]; linarith [ht.2])
    (fun ψ hψ => cap841_supportFn_Hβ hθ hω0 hωθ ⟨le_trans (by simp only [be]; linarith [ht.1])
      hψ.1, hψ.2⟩) (cap841_hasDerivAt_Hβ hθ hω0 hωθ t) ?_
  rw [cap841_supportFn_be hθ hω0 hωθ ht', (prop841_arms _ t).2.2.1]

theorem cap841_vtxM_be {t : ℝ} (ht : t ∈ Ioc 0 ω) :
    vtxM (cap841K θ ω) (be t) = prop841cβ θ ω (prop841Z θ ω) t := by
  have ht' : t ∈ Icc 0 ω := Ioc_subset_Icc_self ht
  refine cap841_vtxM_of (cap841_isCompact hθ hω0 hωθ) (cap841_nonempty hθ hω0 hωθ)
    (H := cap841Hβ θ ω) (a := be 0) (by simp only [be]; linarith [ht.1])
    (fun ψ hψ => cap841_supportFn_Hβ hθ hω0 hωθ ⟨hψ.1, le_trans hψ.2
      (by simp only [be]; linarith [ht.2])⟩) (cap841_hasDerivAt_Hβ hθ hω0 hωθ t) ?_
  rw [cap841_supportFn_be hθ hω0 hωθ ht', (prop841_arms _ t).2.2.1]

end vtx

/-! ## No end edges, the upper segments, and the arms -/

section edges

variable (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω ≤ θ)
include hθ hω0 hωθ

omit hθ hω0 hωθ in
theorem cap841_vtxM_eq_sub (K : Set ℝ²) (φ : ℝ) :
    vtxM K φ = vtxP K φ - edgeLength K φ • v φ := by
  rw [← vtxP_sub_vtxM]; abel

/-- **No end edge at `α(0)`.** -/
theorem cap841_no_end_al :
    edgeLength (cap841K θ ω) (al θ 0) = 0 ∧
      vtxM (cap841K θ ω) (al θ 0) = prop841cα θ ω (prop841Z θ ω) 0 := by
  have hK := cap841_isCompact hθ hω0 hωθ
  have hne := cap841_nonempty hθ hω0 hωθ
  have hs := cap841_sin_pos hθ hω0 hωθ
  have hP := cap841_vtxP_al hθ hω0 hωθ (t := 0) ⟨le_rfl, hω0⟩
  have hℓ := edgeLength_nonneg hK hne (al θ 0)
  have hM := cap841_vtxM_eq_sub (cap841K θ ω) (al θ 0)
  have h1 := (cap841_mem_iff.1 (vtxM_mem hK hne (al θ 0))).1.1.1
  rw [← inner_u_be_zero, hM, hP, inner_sub_left, real_inner_smul_left, cap841_vα_e2,
    inner_u_be_zero, (cap841_cα_zero hθ hω0 hωθ).1, sub_zero] at h1
  have h0 : edgeLength (cap841K θ ω) (al θ 0) = 0 := by nlinarith
  refine ⟨h0, ?_⟩
  rw [hM, hP, h0, zero_smul, sub_zero]

/-- **No end edge at `β(ω)`.** -/
theorem cap841_no_end_be :
    edgeLength (cap841K θ ω) (be ω) = 0 ∧
      vtxP (cap841K θ ω) (be ω) = prop841cβ θ ω (prop841Z θ ω) ω := by
  have hK := cap841_isCompact hθ hω0 hωθ
  have hne := cap841_nonempty hθ hω0 hωθ
  have hs := cap841_sin_pos hθ hω0 hωθ
  have hM := cap841_vtxM_be hθ hω0 hωθ (t := ω) ⟨hω0, le_rfl⟩
  have hℓ := edgeLength_nonneg hK hne (be ω)
  have hP : vtxP (cap841K θ ω) (be ω) =
      prop841cβ θ ω (prop841Z θ ω) ω + edgeLength (cap841K θ ω) (be ω) • v (be ω) := by
    rw [← hM, ← vtxP_sub_vtxM]; abel
  have h1 := (cap841_mem_iff.1 (vtxP_mem hK hne (be ω))).1.2.1
  have hr := (cap841_reflect_coords hθ hω0 hωθ 0).2
  rw [sub_zero, (cap841_cα_zero hθ hω0 hωθ).1] at hr
  rw [hP, inner_add_left, real_inner_smul_left, hr, cap841_vβ_uα,
    show ω - ω - θ = -θ by ring, sin_neg, zero_add] at h1
  have h0 : edgeLength (cap841K θ ω) (be ω) = 0 := by nlinarith
  refine ⟨h0, ?_⟩
  rw [hP, h0, zero_smul, add_zero]

theorem cap841_vtxM_al' {t : ℝ} (ht : t ∈ Icc 0 ω) :
    vtxM (cap841K θ ω) (al θ t) = prop841cα θ ω (prop841Z θ ω) t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; exact (cap841_no_end_al hθ hω0 hωθ).2
  · exact cap841_vtxM_al hθ hω0 hωθ ⟨h, ht.2⟩

theorem cap841_vtxP_be' {t : ℝ} (ht : t ∈ Icc 0 ω) :
    vtxP (cap841K θ ω) (be t) = prop841cβ θ ω (prop841Z θ ω) t := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · subst h; exact (cap841_no_end_be hθ hω0 hωθ).2
  · exact cap841_vtxP_be hθ hω0 hωθ ⟨ht.1, h⟩

/-- The contact points of `K`: `v^±_K(α(t)) = c_α(t)` and `v^±_K(β(t)) = c_β(t)`, except
`v⁺_K(α(ω))` and `v⁻_K(β(0))`, which are the far ends of the upper segments. -/
theorem cap841_vtx :
    (∀ t ∈ Icc 0 ω, vtxM (cap841K θ ω) (al θ t) = prop841cα θ ω (prop841Z θ ω) t) ∧
    (∀ t ∈ Ico 0 ω, vtxP (cap841K θ ω) (al θ t) = prop841cα θ ω (prop841Z θ ω) t) ∧
    (∀ t ∈ Icc 0 ω, vtxP (cap841K θ ω) (be t) = prop841cβ θ ω (prop841Z θ ω) t) ∧
    (∀ t ∈ Ioc 0 ω, vtxM (cap841K θ ω) (be t) = prop841cβ θ ω (prop841Z θ ω) t) :=
  ⟨fun _ ht => cap841_vtxM_al' hθ hω0 hωθ ht, fun _ ht => cap841_vtxP_al hθ hω0 hωθ ht,
    fun _ ht => cap841_vtxP_be' hθ hω0 hωθ ht, fun _ ht => cap841_vtxM_be hθ hω0 hωθ ht⟩

/-- **The arms of `K` are `f` and `g`** (Section 7.1): `f^± = f` and `g^± = g`, except at the two
upper segments (`f⁺(ω)` and `g⁻(0)`). -/
theorem cap841_arms :
    (∀ t ∈ Icc 0 ω, Acute.armFm θ (cap841K θ ω) t = prop841f θ t) ∧
    (∀ t ∈ Ico 0 ω, Acute.armFp θ (cap841K θ ω) t = prop841f θ t) ∧
    (∀ t ∈ Icc 0 ω, Acute.armGp θ (cap841K θ ω) t = prop841f θ (ω - t)) ∧
    (∀ t ∈ Ioc 0 ω, Acute.armGm θ (cap841K θ ω) t = prop841f θ (ω - t)) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [Acute.armFm, cap841_outerC hθ hω0 hωθ ht, cap841_vtxM_al' hθ hω0 hωθ ht]
    exact (prop841_arms _ t).2.1
  · rw [Acute.armFp, cap841_outerC hθ hω0 hωθ (Ico_subset_Icc_self ht), cap841_vtxP_al hθ hω0 hωθ ht]
    exact (prop841_arms _ t).2.1
  · rw [Acute.armGp, cap841_outerC hθ hω0 hωθ ht, cap841_vtxP_be' hθ hω0 hωθ ht]
    exact (prop841_arms _ t).2.2.2
  · rw [Acute.armGm, cap841_outerC hθ hω0 hωθ (Ioc_subset_Icc_self ht), cap841_vtxM_be hθ hω0 hωθ ht]
    exact (prop841_arms _ t).2.2.2

/-- **No end edges**: `σ_K({α(0)}) = σ_K({β(ω)}) = 0`. More generally `σ_K` has no atoms on the
two arcs of normals away from the upper segments. -/
theorem cap841_no_end_edges :
    sigmaK (cap841K θ ω) {al θ 0} = 0 ∧ sigmaK (cap841K θ ω) {be ω} = 0 ∧
    (∀ t ∈ Ico 0 ω, edgeLength (cap841K θ ω) (al θ t) = 0) ∧
    (∀ t ∈ Ioc 0 ω, edgeLength (cap841K θ ω) (be t) = 0) := by
  have hK := cap841_isCompact hθ hω0 hωθ
  have hne := cap841_nonempty hθ hω0 hωθ
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [sigmaK_singleton hK hne, (cap841_no_end_al hθ hω0 hωθ).1, ENNReal.ofReal_zero]
  · rw [sigmaK_singleton hK hne, (cap841_no_end_be hθ hω0 hωθ).1, ENNReal.ofReal_zero]
  · have e := vtxP_sub_vtxM (cap841K θ ω) (al θ t)
    rw [cap841_vtxP_al hθ hω0 hωθ ht, cap841_vtxM_al' hθ hω0 hωθ (Ico_subset_Icc_self ht),
      sub_self] at e
    exact (smul_eq_zero.1 e.symm).resolve_right fun h => by simpa [h] using norm_v (al θ t)
  · have e := vtxP_sub_vtxM (cap841K θ ω) (be t)
    rw [cap841_vtxP_be' hθ hω0 hωθ (Ioc_subset_Icc_self ht), cap841_vtxM_be hθ hω0 hωθ ht,
      sub_self] at e
    exact (smul_eq_zero.1 e.symm).resolve_right fun h => by simpa [h] using norm_v (be t)

end edges

/-- **The upper segments, partial turn.** For `ω < θ` the edge of `K` at `α(ω)` is the segment
from `c_α(ω)` to `Z` and the edge at `β(0)` is the segment from `Z` to `c_β(0)`; each has length
`1/s`. -/
theorem cap841_upper_partial (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω < θ) :
    vtxM (cap841K θ ω) (al θ ω) = prop841cα θ ω (prop841Z θ ω) ω ∧
    vtxP (cap841K θ ω) (al θ ω) = prop841Z θ ω ∧
    edgeLength (cap841K θ ω) (al θ ω) = 1 / sin θ ∧
    vtxM (cap841K θ ω) (be 0) = prop841Z θ ω ∧
    vtxP (cap841K θ ω) (be 0) = prop841cβ θ ω (prop841Z θ ω) 0 ∧
    edgeLength (cap841K θ ω) (be 0) = 1 / sin θ := by
  have hωθ' := hωθ.le
  have hK := cap841_isCompact hθ hω0 hωθ'
  have hne := cap841_nonempty hθ hω0 hωθ'
  have hs := cap841_sin_pos hθ hω0 hωθ'
  have hc := (cap841_cos_pos hθ hω0 hωθ').ne'
  have hε : 0 < sin (θ - ω) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hZ := cap841_mem_Z hθ hω0 hωθ'
  have hZn := cap841_Zn hθ hω0 hωθ'
  have hZ1 : ⟪prop841Z θ ω, u (be 0)⟫ = 1 := by rw [inner_u_be_zero, cap841_Z1]
  -- the edge at `α(ω)`
  have hMa := cap841_vtxM_al hθ hω0 hωθ' (t := ω) ⟨hω0, le_rfl⟩
  have hPa : vtxP (cap841K θ ω) (al θ ω) = prop841Z θ ω +
      (edgeLength (cap841K θ ω) (al θ ω) - 1 / sin θ) • v (al θ ω) := by
    rw [← sub_add_cancel (vtxP (cap841K θ ω) (al θ ω)) (vtxM (cap841K θ ω) (al θ ω)),
      vtxP_sub_vtxM, hMa, (prop841_cα_end hc _).1, sub_smul]; abel
  have ha1 := (cap841_mem_iff.1 (vtxP_mem hK hne (al θ ω))).1.1.2
  rw [← inner_u_be_zero, hPa, inner_add_left, real_inner_smul_left, hZ1, cap841_vα_e2] at ha1
  have hZea : prop841Z θ ω ∈ edge (cap841K θ ω) (al θ ω) :=
    ⟨hZ, by show ⟪_, _⟫ = _; rw [cap841_supportFn_end hθ hω0 hωθ', hZn]⟩
  have ha2 := inner_v_le_edgeMax hK hZea
  rw [← inner_vtxP_v, hPa, inner_add_left, real_inner_smul_left, inner_v_v] at ha2
  have hla : edgeLength (cap841K θ ω) (al θ ω) = 1 / sin θ := by nlinarith
  -- the edge at `β(0)`
  have hPb := cap841_vtxP_be hθ hω0 hωθ' (t := 0) ⟨le_rfl, hω0⟩
  have hMb : vtxM (cap841K θ ω) (be 0) = prop841Z θ ω +
      (1 / sin θ - edgeLength (cap841K θ ω) (be 0)) • v (be 0) := by
    rw [cap841_vtxM_eq_sub, hPb, (prop841_cβ_zero hc _).1, sub_smul]; abel
  have hb1 := (cap841_mem_iff.1 (vtxM_mem hK hne (be 0))).1.2.2
  rw [hMb, inner_add_left, real_inner_smul_left, hZn, cap841_vβ_uα,
    show ω - 0 - θ = -(θ - ω) by ring, sin_neg] at hb1
  have hZeb : prop841Z θ ω ∈ edge (cap841K θ ω) (be 0) :=
    ⟨hZ, by show ⟪_, _⟫ = _; rw [cap841_supportFn_be hθ hω0 hωθ' ⟨le_rfl, hω0.le⟩,
      cap841_hB_zero hθ hω0 hωθ', hZ1]⟩
  have hb2 := edgeMin_le_inner_v hK hZeb
  rw [← inner_vtxM_v, hMb, inner_add_left, real_inner_smul_left, inner_v_v] at hb2
  have hlb : edgeLength (cap841K θ ω) (be 0) = 1 / sin θ := by nlinarith
  refine ⟨hMa, ?_, hla, ?_, hPb, hlb⟩
  · rw [hPa, hla, sub_self, zero_smul, add_zero]
  · rw [hMb, hlb, sub_self, zero_smul, add_zero]

/-- **The top edge, full turn.** For `ω = θ` the edge of `K` at `π/2 = α(θ) = β(0)` runs from
`c_β(0)` to `c_α(θ)` through `Z`, with length `2/s`. -/
theorem cap841_upper_full (hθ0 : 0 < θ) (hθ : θ < π / 2) :
    vtxM (cap841K θ θ) (π / 2) = prop841cα θ θ (prop841Z θ θ) θ ∧
    vtxP (cap841K θ θ) (π / 2) = prop841cβ θ θ (prop841Z θ θ) 0 ∧
    edgeLength (cap841K θ θ) (π / 2) = 2 / sin θ := by
  have hc := (cap841_cos_pos hθ hθ0 le_rfl).ne'
  have hM := cap841_vtxM_al hθ hθ0 le_rfl (t := θ) ⟨hθ0, le_rfl⟩
  have hP := cap841_vtxP_be hθ hθ0 le_rfl (t := 0) ⟨le_rfl, hθ0⟩
  rw [al_self] at hM
  rw [be_zero] at hP
  refine ⟨hM, hP, ?_⟩
  have e := vtxP_sub_vtxM (cap841K θ θ) (π / 2)
  rw [hM, hP, (prop841_cβ_zero hc _).1, (prop841_cα_end hc _).1, al_self, be_zero] at e
  have := congrArg (fun p => ⟪p, v (π / 2)⟫) e
  simp only [real_inner_smul_left, inner_v_v, mul_one, inner_sub_left, inner_add_left] at this
  rw [← this]
  ring

/-! ## The radii -/

section radii

variable (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω ≤ θ)
include hθ hω0 hωθ

omit hθ hω0 hωθ in
theorem cap841_continuous_ρA : Continuous (cap841ρA θ ω) := by
  unfold cap841ρA prop841f; fun_prop

omit hθ hω0 hωθ in
theorem cap841_continuous_ρB : Continuous (cap841ρB θ) := by
  unfold cap841ρB prop841f; fun_prop

/-- **The radius of the `α`-arc.** `σ_K` has density `ρ_α = (g − τ)/s` in the variable `t` on the
arc of normals `α((0, ω))`: `σ_K((α(t₁), α(t₂)]) = ∫_{t₁}^{t₂} ρ_α` for `0 ≤ t₁ ≤ t₂ < ω`. (At
`t₂ = ω` the atom of the upper segment at `α(ω)` is added.) -/
theorem cap841_radii_al {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ < ω) :
    (sigmaK (cap841K θ ω) (Ioc (al θ t₁) (al θ t₂))).toReal =
      ∫ t in t₁..t₂, cap841ρA θ ω t := by
  have hK := cap841_isCompact hθ hω0 hωθ
  have hne := cap841_nonempty hθ hω0 hωθ
  set G : ℝ → ℝ := fun t => ⟪prop841cα θ ω (prop841Z θ ω) t, v (al θ t)⟫ +
    ∫ s in (0 : ℝ)..(al θ t), supportFn (cap841K θ ω) s with hG
  have hGd : ∀ x ∈ Icc 0 ω, HasDerivAt G (cap841ρA θ ω x) x := by
    intro x hx
    have hva : HasDerivAt (fun s => v (al θ s)) (-u (al θ x)) x :=
      (hasDerivAt_v (al θ x)).comp_add_const x (π / 2 - θ)
    have h1 := (cap841_dα hθ hω0 hωθ x).inner ℝ hva
    have h2 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..(al θ t), supportFn (cap841K θ ω) s)
        (supportFn (cap841K θ ω) (al θ x)) x :=
      ((continuous_supportFn hK hne).integral_hasStrictDerivAt 0 (al θ x)).hasDerivAt.comp_add_const
        x (π / 2 - θ)
    refine (h1.add h2).congr_deriv ?_
    rw [cap841_supportFn_al hθ hω0 hωθ hx, ← (prop841_arms _ x).1, inner_neg_right,
      real_inner_smul_left, inner_v_v]
    ring
  have hval : ∀ t ∈ Ico 0 ω, arcFn (cap841K θ ω) (al θ t) = G t := fun t ht => by
    rw [arcFn, cap841_vtxP_al hθ hω0 hωθ ht]
  have hmono : al θ t₁ ≤ al θ t₂ := by simp only [al]; linarith
  rw [sigmaK_Ioc_toReal hK hne hmono, hval t₂ ⟨by linarith, h2⟩, hval t₁ ⟨h0, by linarith⟩]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hGd x ?_)
    ((cap841_continuous_ρA).intervalIntegrable _ _)).symm
  rw [uIcc_of_le h12] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **The radius of the `β`-arc.** `σ_K` has density `ρ_β = (f − τ)/s` in the variable `t` on the
arc of normals `β((0, ω])`: `σ_K((β(t₁), β(t₂)]) = ∫_{t₁}^{t₂} ρ_β` for `0 ≤ t₁ ≤ t₂ ≤ ω`. -/
theorem cap841_radii_be {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ ω) :
    (sigmaK (cap841K θ ω) (Ioc (be t₁) (be t₂))).toReal = ∫ t in t₁..t₂, cap841ρB θ t := by
  have hK := cap841_isCompact hθ hω0 hωθ
  have hne := cap841_nonempty hθ hω0 hωθ
  set G : ℝ → ℝ := fun t => ⟪prop841cβ θ ω (prop841Z θ ω) t, v (be t)⟫ +
    ∫ s in (0 : ℝ)..(be t), supportFn (cap841K θ ω) s with hG
  have hGd : ∀ x ∈ Icc 0 ω, HasDerivAt G (cap841ρB θ x) x := by
    intro x hx
    have hvb : HasDerivAt (fun s => v (be s)) (-u (be x)) x :=
      (hasDerivAt_v (be x)).comp_add_const x (π / 2)
    have h1 := (cap841_dβ hθ hω0 hωθ x).inner ℝ hvb
    have h2 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..(be t), supportFn (cap841K θ ω) s)
        (supportFn (cap841K θ ω) (be x)) x :=
      ((continuous_supportFn hK hne).integral_hasStrictDerivAt 0 (be x)).hasDerivAt.comp_add_const
        x (π / 2)
    refine (h1.add h2).congr_deriv ?_
    rw [cap841_supportFn_be hθ hω0 hωθ hx, ← (prop841_arms _ x).2.2.1, inner_neg_right,
      real_inner_smul_left, inner_v_v]
    ring
  have hval : ∀ t ∈ Icc 0 ω, arcFn (cap841K θ ω) (be t) = G t := fun t ht => by
    rw [arcFn, cap841_vtxP_be' hθ hω0 hωθ ht]
  have hmono : be t₁ ≤ be t₂ := by simp only [be]; linarith
  rw [sigmaK_Ioc_toReal hK hne hmono, hval t₂ ⟨by linarith, h2⟩, hval t₁ ⟨h0, by linarith⟩]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hGd x ?_)
    ((cap841_continuous_ρB).intervalIntegrable _ _)).symm
  rw [uIcc_of_le h12] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

end radii

/-! ## Proposition 8.4.1 -/

/-- **Proposition 8.4.1 (Stationary cap).** For `0 < ω ≤ θ < π/2`, the outer corner
`y = Z + (f − 1/s) v_α − (g − 1/s) v_β` (8.10) defines an `ω`-cap `K_{θ,ω}` (`cap841K θ ω`):
* `K` is an `ω`-cap (Definition 5.3.1) whose outer corner is `y(t)` for `t ∈ [0, ω]`;
* its arms are `f` and `g`: `f^±(t) = f(t)` and `g^±(t) = g(t)`, except `f⁺(ω)` and `g⁻(0)`, which
  end at the upper segments (`cap841_upper_partial`, `cap841_upper_full`);
* its radii are `ρ_α = (g − τ)/s` and `ρ_β = (f − τ)/s`: these are the densities of `σ_K` on the two
  arcs of normals, in the variable `t`;
* it has no end edges: `σ_K({α(0)}) = σ_K({β(ω)}) = 0`. -/
theorem prop841_cap (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω ≤ θ) :
    IsCapθ θ ω (cap841K θ ω) ∧
    (∀ t ∈ Icc 0 ω, outerC θ (cap841K θ ω) t = prop841y θ ω (prop841Z θ ω) t) ∧
    ((∀ t ∈ Icc 0 ω, Acute.armFm θ (cap841K θ ω) t = prop841f θ t) ∧
      (∀ t ∈ Ico 0 ω, Acute.armFp θ (cap841K θ ω) t = prop841f θ t) ∧
      (∀ t ∈ Icc 0 ω, Acute.armGp θ (cap841K θ ω) t = prop841f θ (ω - t)) ∧
      (∀ t ∈ Ioc 0 ω, Acute.armGm θ (cap841K θ ω) t = prop841f θ (ω - t))) ∧
    (∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ < ω →
      (sigmaK (cap841K θ ω) (Ioc (al θ t₁) (al θ t₂))).toReal =
        ∫ t in t₁..t₂, cap841ρA θ ω t) ∧
    (∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ ω →
      (sigmaK (cap841K θ ω) (Ioc (be t₁) (be t₂))).toReal = ∫ t in t₁..t₂, cap841ρB θ t) ∧
    sigmaK (cap841K θ ω) {al θ 0} = 0 ∧ sigmaK (cap841K θ ω) {be ω} = 0 :=
  ⟨cap841_isCapθ hθ hω0 hωθ, fun _ ht => cap841_outerC hθ hω0 hωθ ht, cap841_arms hθ hω0 hωθ,
    fun _ _ h0 h12 h2 => cap841_radii_al hθ hω0 hωθ h0 h12 h2,
    fun _ _ h0 h12 h2 => cap841_radii_be hθ hω0 hωθ h0 h12 h2,
    (cap841_no_end_edges hθ hω0 hωθ).1, (cap841_no_end_edges hθ hω0 hωθ).2.1⟩

/-- **Proposition 8.4.1, full turn.** `K_θ := K_{θ,θ}` has `y(0) = (0, 1)` and lower contact
`c_α(0) = (c/s, 0)`, and its top edge runs from `Z − (1/s, 0)` to `Z + (1/s, 0)`, with length
`2/s`. -/
theorem prop841_cap_full (hθ0 : 0 < θ) (hθ : θ < π / 2) :
    outerC θ (cap841K θ θ) 0 = !₂[0, 1] ∧
    vtxM (cap841K θ θ) (al θ 0) = !₂[cos θ / sin θ, 0] ∧
    vtxP (cap841K θ θ) (al θ 0) = !₂[cos θ / sin θ, 0] ∧
    vtxP (cap841K θ θ) (π / 2) = prop841Z θ θ - !₂[1 / sin θ, 0] ∧
    vtxM (cap841K θ θ) (π / 2) = prop841Z θ θ + !₂[1 / sin θ, 0] ∧
    edgeLength (cap841K θ θ) (π / 2) = 2 / sin θ := by
  obtain ⟨h1, h2, h3, h4, -⟩ := prop841_full hθ0 hθ
  obtain ⟨hM, hP, hl⟩ := cap841_upper_full hθ0 hθ
  refine ⟨?_, ?_, ?_, hP.trans h3, hM.trans h4, hl⟩
  · rw [cap841_outerC hθ hθ0 le_rfl ⟨le_rfl, hθ0.le⟩, h1]
  · rw [(cap841_no_end_al hθ hθ0 le_rfl).2, h2]
  · rw [cap841_vtxP_al hθ hθ0 le_rfl ⟨le_rfl, hθ0⟩, h2]

/-- The support data of `K_{θ,ω}` are the stationary data of the functional: `h_K(α(t)) = 1 + a*`,
`h_K(β(t)) = 1 + b*` (`FnP.AsP`, `FnP.BsP` for a partial turn). -/
theorem cap841_supportData_partial (hθ : θ < π / 2) (hω0 : 0 < ω) (hωθ : ω < θ) {t : ℝ}
    (ht : t ∈ Icc 0 ω) :
    supportFn (cap841K θ ω) (al θ t) = 1 + FnP.AsP θ ω t ∧
      supportFn (cap841K θ ω) (be t) = 1 + FnP.BsP θ ω t := by
  have hs := (cap841_sin_pos hθ hω0 hωθ.le).ne'
  have hc := (cap841_cos_pos hθ hω0 hωθ.le).ne'
  rw [cap841_supportFn_al hθ hω0 hωθ.le ht, cap841_supportFn_be hθ hω0 hωθ.le ht]
  exact prop841_support_partial hωθ hs hc t

/-- The support data of `K_θ` (full turn): `h_K(α(t)) = 1 + a*`, `h_K(β(t)) = 1 + b*`
(`Fn.As`, `Fn.Bs`). -/
theorem cap841_supportData_full (hθ0 : 0 < θ) (hθ : θ < π / 2) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    supportFn (cap841K θ θ) (al θ t) = 1 + Fn.As θ t ∧
      supportFn (cap841K θ θ) (be t) = 1 + Fn.Bs θ t := by
  have hs := (cap841_sin_pos hθ hθ0 le_rfl).ne'
  have hc := (cap841_cos_pos hθ hθ0 le_rfl).ne'
  rw [cap841_supportFn_al hθ hθ0 le_rfl ht, cap841_supportFn_be hθ hθ0 le_rfl ht]
  exact prop841_support_full hs hc t

end AngledSofa.Paper
