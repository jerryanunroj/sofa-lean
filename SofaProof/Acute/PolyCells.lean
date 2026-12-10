import SofaProof.Acute.ArmConv
import Sofa.GapSum
import Sofa.NicheBound
import Sofa.GapArm

/-!
# Polygon caps on a uniform mesh: cells, gaps and width (Sections 7.2–7.3)

For a polygon ω-cap `K` with angle set `Θ_n` (step `δ = ω/n`), the surface area measure on the
fan directions is carried by the mesh normals. This file collects the facts about polygon caps
that the proof of Lemma 7.3.1 and Proposition 7.3.2 uses.

* `polyA`: the normals of a polygon cap as a `Finset`, and `eq_iInter_polyA`.
* `width_pos`: a polygon cap has positive width in every direction.
* `gap_al`, `gap_be`: no normal of `K` points into an open mesh cell.
* `sigmaK_cell_al`, `sigmaK_cell_be`: each mesh cell carries exactly the mass of its right
  endpoint, and the empty arcs `(−π/2, α(0)]` and `(β((n−1)δ), β(ω) + π − θ)` carry none.
* `vtxP_be_const`, `vtxM_al_const`: the contacts are constant on a cell, so the arms are
  Lipschitz there (`kθ_armGp_le_integral`, `kθ_armFm_le_integral`).
-/

noncomputable section

namespace AngledSofa.Acute.SideLimit

open Real Set Sofa MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

variable {θ ω : ℝ} {Θ : Finset ℝ} {K : Set ℝ²} {n : ℕ}

/-! ## The normals of a polygon cap -/

/-- The normals `Θ⋄ ∪ {α(ω) + π, 3π/2}` of a polygon cap, as a `Finset`. -/
def polyA (θ ω : ℝ) (Θ : Finset ℝ) : Finset ℝ := diamondθFin θ ω Θ ∪ {al θ ω + π, 3 * π / 2}

theorem coe_polyA (θ ω : ℝ) (Θ : Finset ℝ) :
    (polyA θ ω Θ : Set ℝ) = polyCapAnglesθ θ ω Θ := by
  rw [polyA, Finset.coe_union, coe_diamondθFin]
  simp [polyCapAnglesθ]

theorem eq_iInter_polyA (h : IsPolyCapθ θ ω Θ K) :
    K = ⋂ r ∈ polyA θ ω Θ, hpLe r (supportFn K r) := by
  calc K = _ := h.2
    _ = _ := by rw [← coe_polyA]; rfl

theorem mem_polyA {r : ℝ} (hr : r ∈ polyA θ ω (uniformAngles ω n)) :
    (∃ i : ℕ, 0 < i ∧ i < n ∧ r = al θ (i * ω / n)) ∨
      (∃ i : ℕ, 0 < i ∧ i < n ∧ r = be (i * ω / n)) ∨
      r = al θ ω ∨ r = π / 2 ∨ r = al θ ω + π ∨ r = 3 * π / 2 := by
  simp only [polyA, diamondθFin, uniformAngles, Finset.mem_union, Finset.mem_image,
    Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with ((⟨t, ⟨i, ⟨hi0, hin⟩, rfl⟩, rfl⟩ | ⟨t, ⟨i, ⟨hi0, hin⟩, rfl⟩, rfl⟩) |
    rfl | rfl) | rfl | rfl
  · exact Or.inl ⟨i, hi0, hin, rfl⟩
  · exact Or.inr (Or.inl ⟨i, hi0, hin, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- A mesh time `iω/n` with `0 < i < n` lies in `(0, ω)`. -/
theorem node_mem (hω : 0 < ω) {i : ℕ} (hi0 : 0 < i) (hin : i < n) :
    0 < (i : ℝ) * ω / n ∧ (i : ℝ) * ω / n < ω := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (hi0.trans hin)
  have hi : (0 : ℝ) < i := by exact_mod_cast hi0
  have hin' : (i : ℝ) < n := by exact_mod_cast hin
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hn]; nlinarith

theorem polyA_bounds (hs : Setup θ ω) {r : ℝ} (hr : r ∈ polyA θ ω (uniformAngles ω n)) :
    0 ≤ r ∧ r ≤ 3 * π / 2 := by
  have := hs.θ_pos; have := hs.θ_le; have := hs.ω_pos; have := hs.ω_le; have := pi_pos
  rcases mem_polyA hr with ⟨i, hi0, hin, rfl⟩ | ⟨i, hi0, hin, rfl⟩ | rfl | rfl | rfl | rfl
  · have := node_mem hs.ω_pos hi0 hin; simp only [al]; constructor <;> linarith
  · have := node_mem hs.ω_pos hi0 hin; simp only [be]; constructor <;> linarith
  · simp only [al]; constructor <;> linarith
  · constructor <;> linarith
  · simp only [al]; constructor <;> linarith
  · constructor <;> linarith

/-- Two directions less than `2π` apart with the same unit normal are equal. -/
theorem eq_of_u_eq {r t : ℝ} (h1 : -(2 * π) < r - t) (h2 : r - t < 2 * π) (h : u r = u t) :
    r = t := by
  have hc : cos (r - t) = 1 := by
    rw [← inner_u_u_eq_cos, h, inner_u_u]
  have := (cos_eq_one_iff_of_lt_of_lt h1 h2).1 hc
  linarith

theorem u_ne_of_polyA (hs : Setup θ ω) {r t : ℝ} (hr : r ∈ polyA θ ω (uniformAngles ω n))
    (ht0 : -(π / 2) < t) (ht1 : t ≤ 3 * π / 2) (hrt : r ≠ t) : u r ≠ u t := by
  have hb := polyA_bounds hs hr
  intro h
  exact hrt (eq_of_u_eq (by linarith) (by linarith) h)

/-- No normal of a polygon cap points to `t ∈ (−π/2, α(ω))` unless `t` is an `α`-node. -/
theorem gap_al (hs : Setup θ ω) {t : ℝ} (ht0 : -(π / 2) < t) (ht1 : t < al θ ω)
    (hnode : ∀ i : ℕ, 0 < i → i < n → al θ (i * ω / n) ≠ t) :
    ∀ r ∈ polyA θ ω (uniformAngles ω n), u r ≠ u t := by
  have := hs.θ_pos; have := hs.θ_le; have := hs.ω_pos; have := hs.ω_le; have := pi_pos
  have hαω : al θ ω ≤ π / 2 := by simp only [al]; linarith
  intro r hr
  refine u_ne_of_polyA hs hr ht0 (by linarith) ?_
  rcases mem_polyA hr with ⟨i, hi0, hin, rfl⟩ | ⟨i, hi0, hin, rfl⟩ | rfl | rfl | rfl | rfl
  · exact hnode i hi0 hin
  · have := node_mem hs.ω_pos hi0 hin; simp only [be]; intro h; linarith
  · exact ne_of_gt ht1
  · intro h; linarith
  · intro h; linarith
  · intro h; linarith

/-- No normal of a polygon cap points to `t ∈ (π/2, α(ω) + π)` unless `t` is a `β`-node. -/
theorem gap_be (hs : Setup θ ω) {t : ℝ} (ht0 : π / 2 < t) (ht1 : t < al θ ω + π)
    (hnode : ∀ i : ℕ, 0 < i → i < n → be (i * ω / n) ≠ t) :
    ∀ r ∈ polyA θ ω (uniformAngles ω n), u r ≠ u t := by
  have := hs.θ_pos; have := hs.θ_le; have := hs.ω_pos; have := hs.ω_le; have := pi_pos
  have hαω : al θ ω ≤ π / 2 := by simp only [al]; linarith
  have hαω' : al θ ω + π ≤ 3 * π / 2 := by linarith
  intro r hr
  refine u_ne_of_polyA hs hr (by linarith) (by linarith) ?_
  rcases mem_polyA hr with ⟨i, hi0, hin, rfl⟩ | ⟨i, hi0, hin, rfl⟩ | rfl | rfl | rfl | rfl
  · have := node_mem hs.ω_pos hi0 hin; simp only [al] at hαω ⊢; intro h; linarith
  · exact hnode i hi0 hin
  · intro h; linarith
  · intro h; linarith
  · exact ne_of_gt ht1
  · intro h; linarith

/-- A point strictly inside a mesh cell is not a mesh point. -/
theorem node_ne_of_mem_cell {δ a t : ℝ} (hδ : 0 < δ) {i j : ℕ}
    (ht : t ∈ Ioo (a + ((j : ℝ) - 1) * δ) (a + j * δ)) : a + i * δ ≠ t := by
  rintro rfl
  have h1 : ((j : ℝ) - 1) * δ < i * δ := by linarith [ht.1]
  have h2 : (i : ℝ) * δ < j * δ := by linarith [ht.2]
  have h1' := lt_of_mul_lt_mul_right h1 hδ.le
  have h2' := lt_of_mul_lt_mul_right h2 hδ.le
  have h3 : i < j := by exact_mod_cast h2'
  have h4 : j < i + 1 := by
    have : (j : ℝ) < i + 1 := by linarith
    exact_mod_cast this
  omega

/-! ## Width -/

/-- Two vectors orthogonal to a common nonzero vector of the plane are parallel. -/
theorem cross_eq_zero_of_inner {w a b : ℝ²} (hw : w ≠ 0) (ha : ⟪w, a⟫ = 0)
    (hb : ⟪w, b⟫ = 0) : cross a b = 0 := by
  rw [inner_eq] at ha hb
  have h0 : w 0 * cross a b = 0 := by unfold cross; linear_combination b 1 * ha - a 1 * hb
  have h1 : w 1 * cross a b = 0 := by unfold cross; linear_combination -(b 0) * ha + a 0 * hb
  by_contra hc
  apply hw
  have hw0 : w 0 = 0 := by simpa [hc] using h0
  have hw1 : w 1 = 0 := by simpa [hc] using h1
  ext i; fin_cases i <;> simp [hw0, hw1]

/-- `cos x ≠ −1` for `|x| < π`. -/
theorem cos_ne_neg_one {x : ℝ} (h1 : -π < x) (h2 : x < π) : cos x ≠ -1 := by
  intro h
  have hc : cos (x + π) = 1 := by rw [cos_add_pi, h, neg_neg]
  have := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith)).1 hc
  linarith

/-- **A polygon cap has positive width in every direction.** If `K` lay in a line `ℓ` with
normal `u_s`, take the average `m` of four points of `K` realizing the support values at
`π/2`, `3π/2`, `α(ω)` and `α(ω) + π`. A constraint of `K` that is active at `m` is active at all
four points, so its normal is parallel to `u_s` and is a mesh normal `α(t)` or `β(t)`,
`0 < t < ω`. These lie in an open arc of length `θ + ω ≤ π`, so all active normals lie on one
side of `u_s`, and a small shift of `m` across `ℓ` stays in `K`. -/
theorem width_pos (hs : Setup θ ω) (hK : IsPolyCapθ θ ω (uniformAngles ω n) K) (s : ℝ) :
    0 < supportFn K s + supportFn K (s + π) := by
  have hc := hK.1
  have hKc := hc.isCompact
  have hne := hc.nonempty
  have hconv := hc.convex
  have hA := eq_iInter_polyA hK
  have := hs.θ_pos; have := hs.θ_le; have := hs.ω_pos; have := hs.ω_le; have := pi_pos
  by_contra hle
  push Not at hle
  have hline : ∀ p ∈ K, ⟪p, u s⟫ = supportFn K s := by
    intro p hp
    have h1 := le_supportFn hKc hp s
    have h2 := le_supportFn hKc hp (s + π)
    rw [u_add_pi, inner_neg_right] at h2
    linarith
  set q0 := vtxP K (3 * π / 2) with hq0
  set q1 := vtxP K (π / 2) with hq1
  set q2 := vtxP K (al θ ω + π) with hq2
  set q3 := vtxP K (al θ ω) with hq3
  have m0 : q0 ∈ K := vtxP_mem hKc hne _
  have m1 : q1 ∈ K := vtxP_mem hKc hne _
  have m2 : q2 ∈ K := vtxP_mem hKc hne _
  have m3 : q3 ∈ K := vtxP_mem hKc hne _
  have e0 : q0 1 = 0 := by
    have := inner_vtxP_u K (3 * π / 2)
    rw [hc.supp_floor, inner_u_three_pi_div_two] at this; linarith
  have e1 : q1 1 = 1 := by
    have := inner_vtxP_u K (π / 2)
    rw [hc.supp_top, inner_u_pi_div_two] at this; exact this
  have e2 : ⟪q2, u (al θ ω)⟫ = 0 := by
    have := inner_vtxP_u K (al θ ω + π)
    rw [hc.supp_end_pi, u_add_pi, inner_neg_right] at this; linarith
  have e3 : ⟪q3, u (al θ ω)⟫ = 1 := by
    have := inner_vtxP_u K (al θ ω); rw [hc.supp_end] at this; exact this
  set m : ℝ² := (1 / 2 : ℝ) • ((1 / 2 : ℝ) • q0 + (1 / 2 : ℝ) • q1) +
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • q2 + (1 / 2 : ℝ) • q3) with hm
  have hmK : m ∈ K :=
    hconv (hconv m0 m1 (by norm_num) (by norm_num) (by norm_num))
      (hconv m2 m3 (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num)
  have hmx : ∀ x : ℝ², ⟪m, x⟫ = (⟪q0, x⟫ + ⟪q1, x⟫ + ⟪q2, x⟫ + ⟪q3, x⟫) / 4 := by
    intro x
    simp only [hm, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
  -- an active constraint is active at the four points
  have hact : ∀ r ∈ polyA θ ω (uniformAngles ω n), ⟪m, u r⟫ = supportFn K r →
      ⟪q1 - q0, u r⟫ = 0 ∧ ⟪q3 - q2, u r⟫ = 0 := by
    intro r _ hr
    have l0 := le_supportFn hKc m0 r
    have l1 := le_supportFn hKc m1 r
    have l2 := le_supportFn hKc m2 r
    have l3 := le_supportFn hKc m3 r
    rw [hmx] at hr
    rw [inner_sub_left, inner_sub_left]
    constructor <;> linarith
  have hw : q1 - q0 ≠ 0 := by
    intro h
    have := congrArg (fun p : ℝ² => p 1) h
    simp only [PiLp.sub_apply, PiLp.zero_apply, e0, e1] at this
    norm_num at this
  have hs1 : ⟪q1 - q0, u s⟫ = 0 := by rw [inner_sub_left, hline _ m1, hline _ m0, sub_self]
  -- active normals are mesh normals in the open arc `(π/2 − θ, π/2 + ω)`
  have harc : ∀ r ∈ polyA θ ω (uniformAngles ω n), ⟪m, u r⟫ = supportFn K r →
      π / 2 - θ < r ∧ r < π / 2 + ω := by
    intro r hr hr'
    obtain ⟨h1, h2⟩ := hact r hr hr'
    rcases mem_polyA hr with ⟨i, hi0, hin, rfl⟩ | ⟨i, hi0, hin, rfl⟩ | rfl | rfl | rfl | rfl
    · have := node_mem hs.ω_pos hi0 hin; simp only [al]; constructor <;> linarith
    · have := node_mem hs.ω_pos hi0 hin; simp only [be]; constructor <;> linarith
    · rw [inner_sub_left, e2, e3] at h2; norm_num at h2
    · rw [inner_sub_left, inner_u_pi_div_two, inner_u_pi_div_two, e0, e1] at h1
      norm_num at h1
    · rw [u_add_pi, inner_neg_right, inner_sub_left, e2, e3] at h2; norm_num at h2
    · rw [inner_sub_left, inner_u_three_pi_div_two, inner_u_three_pi_div_two, e0, e1] at h1
      norm_num at h1
  have hsin : ∀ r ∈ polyA θ ω (uniformAngles ω n), ⟪m, u r⟫ = supportFn K r →
      sin (r - s) = 0 := by
    intro r hr hr'
    have := cross_eq_zero_of_inner hw hs1 (hact r hr hr').1
    rwa [cross_u_u] at this
  -- all active normals lie on one side of `u_s`
  have hside : ∀ r ∈ polyA θ ω (uniformAngles ω n), ∀ r' ∈ polyA θ ω (uniformAngles ω n),
      ⟪m, u r⟫ = supportFn K r → ⟪m, u r'⟫ = supportFn K r' →
      ⟪u s, u r⟫ < 0 → ¬ 0 < ⟪u s, u r'⟫ := by
    intro r hr r' hr' ha ha' hneg hpos
    rw [inner_u_u_sub] at hneg hpos
    have hs0 := hsin r hr ha
    have hs0' := hsin r' hr' ha'
    have hc0 : cos (r - s) = -1 := by
      have := sin_sq_add_cos_sq (r - s); rw [hs0] at this; nlinarith
    have hc0' : cos (r' - s) = 1 := by
      have := sin_sq_add_cos_sq (r' - s); rw [hs0'] at this; nlinarith
    have hcos : cos (r' - r) = -1 := by
      have : r' - r = (r' - s) - (r - s) := by ring
      rw [this, cos_sub, hc0, hc0', hs0, hs0']; ring
    obtain ⟨a1, a2⟩ := harc r hr ha
    obtain ⟨b1, b2⟩ := harc r' hr' ha'
    exact cos_ne_neg_one (by linarith) (by linarith) hcos
  classical
  set σ : ℝ := if ∃ r ∈ polyA θ ω (uniformAngles ω n),
    ⟪m, u r⟫ = supportFn K r ∧ ⟪u s, u r⟫ < 0 then 1 else -1 with hσ
  have hσ0 : σ ≠ 0 := by rw [hσ]; split_ifs <;> norm_num
  have hσact : ∀ r ∈ polyA θ ω (uniformAngles ω n), ⟪m, u r⟫ = supportFn K r →
      σ * ⟪u s, u r⟫ ≤ 0 := by
    intro r hr ha
    rw [hσ]
    split_ifs with h
    · obtain ⟨r₀, hr₀, ha₀, hneg⟩ := h
      have := hside r₀ hr₀ r hr ha₀ ha hneg
      push Not at this; linarith
    · push Not at h
      have := h r hr ha; linarith
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r ∈ polyA θ ω (uniformAngles ω n),
      ⟪m + (σ * ε) • u s, u r⟫ ≤ supportFn K r := by
    refine (Filter.eventually_all_finset _).2 fun r hr => ?_
    have hexp : ∀ ε : ℝ, ⟪m + (σ * ε) • u s, u r⟫ = ⟪m, u r⟫ + ε * (σ * ⟪u s, u r⟫) := by
      intro ε; rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
    by_cases ha : ⟪m, u r⟫ = supportFn K r
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [hexp, ha]
      have := hσact r hr ha
      have : ε * (σ * ⟪u s, u r⟫) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hε) this
      linarith
    · have hlt : ⟪m, u r⟫ < supportFn K r := lt_of_le_of_ne (le_supportFn hKc hmK r) ha
      have hcont : Continuous fun ε : ℝ => ⟪m + (σ * ε) • u s, u r⟫ := by fun_prop
      have hT := hcont.tendsto 0
      simp only [mul_zero, zero_smul, add_zero] at hT
      exact nhdsWithin_le_nhds (hT.eventually (eventually_le_nhds hlt))
  obtain ⟨ε, hε, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hpK : m + (σ * ε) • u s ∈ K := by
    rw [hA]
    exact mem_iInter₂.2 fun r hr => hε r hr
  have h1 := hline _ hpK
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_u_u, hline _ hmK] at h1
  have : σ * ε ≠ 0 := mul_ne_zero hσ0 (ne_of_gt hεpos)
  apply this; linarith

/-! ## Mesh cells -/

/-- The `α`-direction of a mesh point, `α(iω/n) = (π/2 − θ) + i δ`. -/
theorem al_node (θ ω : ℝ) (n i : ℕ) : al θ (i * ω / n) = (π / 2 - θ) + i * (ω / n) := by
  simp only [al]; ring

/-- The `β`-direction of a mesh point, `β(iω/n) = π/2 + i δ`. -/
theorem be_node (ω : ℝ) (n i : ℕ) : be (i * ω / n) = π / 2 + i * (ω / n) := by
  simp only [be]; ring

theorem mul_step_le {j : ℕ} (hω : 0 < ω) (hn : 0 < n) (hjn : j ≤ n) : (j : ℝ) * (ω / n) ≤ ω := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_div_assoc', div_le_iff₀ hn']
  have : (j : ℝ) ≤ n := by exact_mod_cast hjn
  nlinarith

theorem step_pos (hω : 0 < ω) (hn : 0 < n) : 0 < ω / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-- `v⁻_K` is constant on `(a, b]` when the open interval `(a, b)` contains no normal. -/
theorem vtxM_const_on_Ioc_gap (hKc : IsCompact K) (hKne : K.Nonempty) (hconv : Convex ℝ K)
    {A : Finset ℝ} (hA : K = ⋂ r ∈ A, hpLe r (supportFn K r))
    (hwidth : ∀ s, 0 < supportFn K s + supportFn K (s + π)) {a b : ℝ} (hab : a < b)
    (hgap : ∀ t ∈ Ioo a b, ∀ r ∈ A, u r ≠ u t) : ∀ t ∈ Ioc a b, vtxM K t = vtxM K b := by
  have hP := vtxP_const_on_Ico_gap hKc hKne hconv hA hwidth hgap
  have hIoo : ∀ t ∈ Ioo a b, vtxM K t = vtxP K a := by
    intro t ht
    have h0 : edgeLength K t = 0 :=
      edgeLength_eq_zero_of_no_normal hKc hKne hconv hA (hgap t ht) (hwidth t)
    have := vtxP_sub_vtxM K t
    rw [h0, zero_smul, sub_eq_zero] at this
    rw [← this, hP t ⟨ht.1.le, ht.2⟩]
  have hb : vtxM K b = vtxP K a := by
    have h1 := tendsto_vtxP_left hKc hKne b
    have h2 : Tendsto (vtxP K) (𝓝[<] b) (𝓝 (vtxP K a)) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Ioo_mem_nhdsLT hab] with s hs
      exact (hP s ⟨hs.1.le, hs.2⟩).symm
    exact tendsto_nhds_unique h1 h2
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | h
  · rfl
  · rw [hIoo t ⟨ht.1, h⟩, hb]

section Cells

variable (hs : Setup θ ω) (hn : 1 < n) (hK : IsPolyCapθ θ ω (uniformAngles ω n) K)
include hs hn hK

omit hK in
/-- The open `α`-cell `(α((j−1)δ), α(jδ))`, `1 ≤ j ≤ n`, contains no normal of `K`. -/
theorem gap_cell_al {j : ℕ} (hj0 : 0 < j) (hjn : j ≤ n) :
    ∀ t ∈ Ioo (al θ (((j : ℝ) - 1) * (ω / n))) (al θ (j * (ω / n))),
      ∀ r ∈ polyA θ ω (uniformAngles ω n), u r ≠ u t := by
  intro t ht
  have hδ := step_pos hs.ω_pos (by omega : 0 < n)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hjω := mul_step_le hs.ω_pos (by omega : 0 < n) hjn
  have := hs.θ_le
  refine gap_al hs ?_ ?_ fun i _ _ => ?_
  · have := ht.1; simp only [al] at this ⊢; nlinarith [pi_pos]
  · have := ht.2; simp only [al] at this ⊢; linarith
  · rw [al_node]
    refine node_ne_of_mem_cell (j := j) hδ ⟨?_, ?_⟩
    · have := ht.1; simp only [al] at this; linarith
    · have := ht.2; simp only [al] at this; linarith

omit hK in
/-- The open `β`-cell `(β((j−1)δ), β(jδ))`, `1 ≤ j ≤ n`, contains no normal of `K`. -/
theorem gap_cell_be {j : ℕ} (hj0 : 0 < j) (hjn : j ≤ n) :
    ∀ t ∈ Ioo (be (((j : ℝ) - 1) * (ω / n))) (be (j * (ω / n))),
      ∀ r ∈ polyA θ ω (uniformAngles ω n), u r ≠ u t := by
  intro t ht
  have hδ := step_pos hs.ω_pos (by omega : 0 < n)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hjω := mul_step_le hs.ω_pos (by omega : 0 < n) hjn
  have := hs.θ_le; have := hs.θ_pos
  refine gap_be hs ?_ ?_ fun i _ _ => ?_
  · have := ht.1; simp only [be] at this ⊢; nlinarith [pi_pos]
  · have := ht.2; simp only [be, al] at this ⊢; linarith
  · rw [be_node]
    refine node_ne_of_mem_cell (j := j) hδ ⟨?_, ?_⟩
    · have := ht.1; simp only [be] at this; linarith
    · have := ht.2; simp only [be] at this; linarith

/-- **Polygon atoms on the `α`-side**: the cell `(α((j−1)δ), α(jδ)]` carries exactly the mass at
`α(jδ)`. -/
theorem sigmaK_cell_al {j : ℕ} (hj0 : 0 < j) (hjn : j ≤ n) :
    sigmaK K (Ioc (al θ (((j : ℝ) - 1) * (ω / n))) (al θ (j * (ω / n)))) =
      sigmaK K {al θ (j * (ω / n))} := by
  have hδ := step_pos hs.ω_pos (by omega : 0 < n)
  refine sigmaK_Ioc_eq_singleton_of_gap hK.1.isCompact hK.1.nonempty hK.1.convex
    (eq_iInter_polyA hK) (width_pos hs hK) ?_ (gap_cell_al hs hn hj0 hjn)
  simp only [al]; linarith

/-- **Polygon atoms on the `β`-side**: the cell `(β((j−1)δ), β(jδ)]` carries exactly the mass at
`β(jδ)`. -/
theorem sigmaK_cell_be {j : ℕ} (hj0 : 0 < j) (hjn : j ≤ n) :
    sigmaK K (Ioc (be (((j : ℝ) - 1) * (ω / n))) (be (j * (ω / n)))) =
      sigmaK K {be (j * (ω / n))} := by
  have hδ := step_pos hs.ω_pos (by omega : 0 < n)
  refine sigmaK_Ioc_eq_singleton_of_gap hK.1.isCompact hK.1.nonempty hK.1.convex
    (eq_iInter_polyA hK) (width_pos hs hK) ?_ (gap_cell_be hs hn hj0 hjn)
  simp only [be]; linarith

omit hn in
/-- **The empty arc before `α(0)`** (proof of Proposition 7.3.2): `σ_K((x, α(0)]) = 0` for
`−π/2 < x`. -/
theorem sigmaK_Ioc_al_zero {x : ℝ} (hx : -(π / 2) < x) : sigmaK K (Ioc x (al θ 0)) = 0 := by
  have := hs.θ_pos; have := hs.θ_le; have := hs.ω_pos
  have hKc := hK.1.isCompact
  have hne := hK.1.nonempty
  have hnode : ∀ t, t ≤ al θ 0 → ∀ i : ℕ, 0 < i → i < n → al θ (i * ω / n) ≠ t := by
    intro t ht i hi0 hin h
    have := (node_mem hs.ω_pos hi0 hin).1
    rw [← h] at ht; simp only [al] at ht; linarith
  have hlt : al θ 0 < al θ ω := by simp only [al]; linarith
  rcases le_or_gt (al θ 0) x with hx0 | hx0
  · rw [Ioc_eq_empty (not_lt.2 hx0), measure_empty]
  rw [sigmaK_Ioc_eq_singleton_of_gap hKc hne hK.1.convex (eq_iInter_polyA hK) (width_pos hs hK)
    hx0 fun t ht => gap_al hs (by linarith [ht.1]) (by linarith [ht.2]) (hnode t ht.2.le),
    sigmaK_singleton hKc hne, edgeLength_eq_zero_of_no_normal hKc hne hK.1.convex
    (eq_iInter_polyA hK) (gap_al hs (by simp only [al]; linarith) hlt (hnode _ le_rfl))
    (width_pos hs hK _), ENNReal.ofReal_zero]

/-- **The empty arc after `β(ω)`**: `σ_K((β((n−1)δ), y]) = 0` for `y < α(ω) + π`. -/
theorem sigmaK_Ioc_be_last {y : ℝ} (hy : y < al θ ω + π) :
    sigmaK K (Ioc (be (((n : ℝ) - 1) * (ω / n))) y) = 0 := by
  have := hs.θ_pos; have := hs.θ_le; have := hs.ω_pos
  have hKc := hK.1.isCompact
  have hne := hK.1.nonempty
  have hδ := step_pos hs.ω_pos (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.le
  have hlast : π / 2 ≤ be (((n : ℝ) - 1) * (ω / n)) := by
    simp only [be]; nlinarith
  have hnode : ∀ t, be (((n : ℝ) - 1) * (ω / n)) < t →
      ∀ i : ℕ, 0 < i → i < n → be (i * ω / n) ≠ t := by
    intro t ht i _ hin h
    have hin' : (i : ℝ) ≤ n - 1 := by
      have : i ≤ n - 1 := by omega
      have h' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [← h']; exact_mod_cast this
    rw [← h, be_node] at ht; simp only [be] at ht; nlinarith
  rcases le_or_gt y (be (((n : ℝ) - 1) * (ω / n))) with hy0 | hy0
  · rw [Ioc_eq_empty (not_lt.2 hy0), measure_empty]
  rw [sigmaK_Ioc_eq_singleton_of_gap hKc hne hK.1.convex (eq_iInter_polyA hK) (width_pos hs hK)
    hy0 fun t ht => gap_be hs (by linarith [ht.1]) (by linarith [ht.2]) (hnode t ht.1),
    sigmaK_singleton hKc hne, edgeLength_eq_zero_of_no_normal hKc hne hK.1.convex
    (eq_iInter_polyA hK) (gap_be hs (by linarith) hy (hnode _ hy0))
    (width_pos hs hK _), ENNReal.ofReal_zero]

/-- On the cell `[jδ, (j+1)δ)` the contact `v⁺_K(β(·))` is constant. -/
theorem vtxP_be_const {j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    ∀ s ∈ Ico ((j : ℝ) * (ω / n)) (j * (ω / n) + ω / n),
      vtxP K (be s) = vtxP K (be (j * (ω / n))) := by
  intro s hs'
  have hgap := gap_cell_be hs hn (j := j + 1) (by omega) (by omega)
  push_cast at hgap
  simp only [add_sub_cancel_right] at hgap
  have hgap' : ∀ t ∈ Ioo (be (j * (ω / n))) (be (j * (ω / n)) + ω / n),
      ∀ r ∈ polyA θ ω (uniformAngles ω n), u r ≠ u t := by
    intro t ht
    refine hgap t ⟨ht.1, ?_⟩
    have := ht.2; simp only [be] at this ⊢; linarith
  refine vtxP_const_on_Ico_gap hK.1.isCompact hK.1.nonempty hK.1.convex (eq_iInter_polyA hK)
    (width_pos hs hK) hgap' (be s) ⟨?_, ?_⟩
  · simp only [be]; linarith [hs'.1]
  · simp only [be]; linarith [hs'.2]

/-- On the cell `((j−1)δ, jδ]` the contact `v⁻_K(α(·))` is constant. -/
theorem vtxM_al_const {j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    ∀ s ∈ Ioc ((j : ℝ) * (ω / n) - ω / n) (j * (ω / n)),
      vtxM K (al θ s) = vtxM K (al θ (j * (ω / n))) := by
  intro s hs'
  have hδ := step_pos hs.ω_pos (by omega : 0 < n)
  have hgap := gap_cell_al hs hn (j := j) hj0 hjn.le
  have hgap' : ∀ t ∈ Ioo (al θ (j * (ω / n)) - ω / n) (al θ (j * (ω / n))),
      ∀ r ∈ polyA θ ω (uniformAngles ω n), u r ≠ u t := by
    intro t ht
    refine hgap t ⟨?_, ht.2⟩
    have := ht.1; simp only [al] at this ⊢; linarith
  refine vtxM_const_on_Ioc_gap hK.1.isCompact hK.1.nonempty hK.1.convex (eq_iInter_polyA hK)
    (width_pos hs hK) (by linarith) hgap' (al θ s) ⟨?_, ?_⟩
  · simp only [al]; linarith [hs'.1]
  · simp only [al]; linarith [hs'.2]

end Cells

/-! ## The arms on a cell -/

/-- The outer corner is `(4R/s)`-Lipschitz. -/
theorem norm_outerC_sub_le' (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty) {R : ℝ}
    (hR : ∀ p ∈ K, ‖p‖ ≤ R) (s t : ℝ) :
    ‖outerC θ K s - outerC θ K t‖ ≤ 4 * R / sin θ * |s - t| := by
  obtain ⟨p, hp⟩ := hne
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR _ hp)
  have hne : K.Nonempty := ⟨p, hp⟩
  have hb := abs_supportFn_sub_le hK hne hR (be s) (be t)
  have ha := abs_supportFn_sub_le hK hne hR (al θ s) (al θ t)
  have hbt := abs_supportFn_le hK hne hR (be t)
  have hat := abs_supportFn_le hK hne hR (al θ t)
  have hvα := norm_v_sub_le (al θ t) (al θ s)
  have hvβ := norm_v_sub_le (be t) (be s)
  have hα : al θ s - al θ t = s - t := by simp only [al]; ring
  have hβ : be s - be t = s - t := by simp only [be]; ring
  rw [hα] at ha hvα
  rw [hβ] at hb hvβ
  rw [outerC, outerC, ← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hθ]
  have key : supportFn K (be s) • v (al θ s) - supportFn K (al θ s) • v (be s) -
      (supportFn K (be t) • v (al θ t) - supportFn K (al θ t) • v (be t)) =
      ((supportFn K (be s) - supportFn K (be t)) • v (al θ s) +
        supportFn K (be t) • (v (al θ s) - v (al θ t))) -
      ((supportFn K (al θ s) - supportFn K (al θ t)) • v (be s) +
        supportFn K (al θ t) • (v (be s) - v (be t))) := by
    simp only [sub_smul, smul_sub]; abel
  rw [key]
  have hbd : ‖((supportFn K (be s) - supportFn K (be t)) • v (al θ s) +
        supportFn K (be t) • (v (al θ s) - v (al θ t))) -
      ((supportFn K (al θ s) - supportFn K (al θ t)) • v (be s) +
        supportFn K (al θ t) • (v (be s) - v (be t)))‖ ≤ 4 * R * |s - t| := by
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_smul, norm_v, norm_v, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]
    have h1 := mul_le_mul hbt hvα (norm_nonneg _) hR0
    have h2 := mul_le_mul hat hvβ (norm_nonneg _) hR0
    linarith
  calc (sin θ)⁻¹ * _ ≤ (sin θ)⁻¹ * (4 * R * |s - t|) := by gcongr
    _ = 4 * R / sin θ * |s - t| := by ring

/-- The Lipschitz constant of the arms on a cell. -/
def lipC (θ R : ℝ) : ℝ := R + 2 * R / sin θ + 4 * R / sin θ

/-- If `v⁺_K(β(·))` takes the same value at `s` and `t`, then
`|g⁺(s) − g⁺(t)| ≤ L |s − t|`. -/
theorem abs_armGp_sub_le (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty) {R : ℝ}
    (hR : ∀ p ∈ K, ‖p‖ ≤ R) {s t : ℝ} (hP : vtxP K (be s) = vtxP K (be t)) :
    |armGp θ K s - armGp θ K t| ≤ lipC θ R * |s - t| := by
  set P := vtxP K (be t)
  have hkey : armGp θ K s - armGp θ K t =
      ⟪P - outerC θ K s, v (be s) - v (be t)⟫ + ⟪outerC θ K t - outerC θ K s, v (be t)⟫ := by
    simp only [armGp, hP, inner_sub_left, inner_sub_right]; ring
  rw [hkey]
  have h1 := abs_real_inner_le_norm (P - outerC θ K s) (v (be s) - v (be t))
  have h2 := abs_real_inner_le_norm (outerC θ K t - outerC θ K s) (v (be t))
  rw [norm_v, mul_one] at h2
  have hPs : ‖P - outerC θ K s‖ ≤ R + 2 * R / sin θ :=
    (norm_sub_le _ _).trans (add_le_add (hR _ (vtxP_mem hK hne _))
      (norm_outerC_le hθ hK hne hR s))
  have hv : ‖v (be s) - v (be t)‖ ≤ |s - t| := by
    have := norm_v_sub_le (be t) (be s); simp only [be] at this ⊢
    rwa [show s + π / 2 - (t + π / 2) = s - t by ring] at this
  have hy := norm_outerC_sub_le' hθ hK hne hR t s
  rw [abs_sub_comm t s] at hy
  have h3 := mul_le_mul hPs hv (norm_nonneg _) (le_trans (norm_nonneg _) hPs)
  calc _ ≤ |⟪P - outerC θ K s, v (be s) - v (be t)⟫| +
        |⟪outerC θ K t - outerC θ K s, v (be t)⟫| := abs_add_le _ _
    _ ≤ (R + 2 * R / sin θ) * |s - t| + 4 * R / sin θ * |s - t| := by linarith
    _ = lipC θ R * |s - t| := by unfold lipC; ring

/-- If `v⁻_K(α(·))` takes the same value at `s` and `t`, then
`|f⁻(s) − f⁻(t)| ≤ L |s − t|`. -/
theorem abs_armFm_sub_le (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty) {R : ℝ}
    (hR : ∀ p ∈ K, ‖p‖ ≤ R) {s t : ℝ} (hQ : vtxM K (al θ s) = vtxM K (al θ t)) :
    |armFm θ K s - armFm θ K t| ≤ lipC θ R * |s - t| := by
  set Q := vtxM K (al θ t)
  have hkey : armFm θ K s - armFm θ K t =
      ⟪outerC θ K s - outerC θ K t, v (al θ s)⟫ +
        ⟪outerC θ K t - Q, v (al θ s) - v (al θ t)⟫ := by
    simp only [armFm, hQ, inner_sub_left, inner_sub_right]; ring
  rw [hkey]
  have h1 := abs_real_inner_le_norm (outerC θ K s - outerC θ K t) (v (al θ s))
  have h2 := abs_real_inner_le_norm (outerC θ K t - Q) (v (al θ s) - v (al θ t))
  rw [norm_v, mul_one] at h1
  have hQt : ‖outerC θ K t - Q‖ ≤ 2 * R / sin θ + R :=
    (norm_sub_le _ _).trans (add_le_add (norm_outerC_le hθ hK hne hR t)
      (hR _ (vtxM_mem hK hne _)))
  have hv : ‖v (al θ s) - v (al θ t)‖ ≤ |s - t| := by
    have := norm_v_sub_le (al θ t) (al θ s); simp only [al] at this ⊢
    rwa [show s + (π / 2 - θ) - (t + (π / 2 - θ)) = s - t by ring] at this
  have hy := norm_outerC_sub_le' hθ hK hne hR s t
  have h3 := mul_le_mul hQt hv (norm_nonneg _) (le_trans (norm_nonneg _) hQt)
  calc _ ≤ |⟪outerC θ K s - outerC θ K t, v (al θ s)⟫| +
        |⟪outerC θ K t - Q, v (al θ s) - v (al θ t)⟫| := abs_add_le _ _
    _ ≤ 4 * R / sin θ * |s - t| + (2 * R / sin θ + R) * |s - t| := by linarith
    _ = lipC θ R * |s - t| := by unfold lipC; ring

/-- `Λ` is `1`-Lipschitz. -/
theorem abs_Λ_sub_le (a b : ℝ) : |Λ a - Λ b| ≤ |a - b| := by
  unfold Λ
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (abs_abs_sub_abs_le_abs_sub a b) ?_)
  have := abs_abs_sub_abs_le_abs_sub a b
  rw [show (1 + |a|) / 2 - (1 + |b|) / 2 = (|a| - |b|) / 2 by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg (|a| - |b|)]

/-- `k_θ` is `(1/s)`-Lipschitz. -/
theorem abs_kθ_sub_le (hθ : 0 < sin θ) (x y : ℝ) : |kθ θ x - kθ θ y| ≤ |x - y| / sin θ := by
  unfold kθ
  refine (abs_Λ_sub_le _ _).trans (le_of_eq ?_)
  rw [← sub_div, abs_div, abs_of_pos hθ]; ring_nf

/-- On a cell `[t, t + δ)` where `v⁺_K(β(·))` is constant,
`k_θ(g⁺(t)) δ ≤ ∫_t^{t+δ} k_θ(g⁺) + (L/s) δ²`. -/
theorem kθ_armGp_le_integral (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty) {R : ℝ}
    (hR : ∀ p ∈ K, ‖p‖ ≤ R) {t δ : ℝ} (hδ : 0 < δ)
    (hP : ∀ s ∈ Ico t (t + δ), vtxP K (be s) = vtxP K (be t)) :
    kθ θ (armGp θ K t) * δ ≤
      (∫ s in Ico t (t + δ), kθ θ (armGp θ K s)) + lipC θ R / sin θ * δ ^ 2 := by
  have hpt : ∀ s ∈ Ico t (t + δ),
      kθ θ (armGp θ K t) - lipC θ R / sin θ * δ ≤ kθ θ (armGp θ K s) := by
    intro s hs'
    have h1 := abs_kθ_sub_le hθ (armGp θ K s) (armGp θ K t)
    have h2 := abs_armGp_sub_le hθ hK hne hR (hP s hs')
    have h3 : |s - t| ≤ δ := by rw [abs_le]; constructor <;> linarith [hs'.1, hs'.2]
    have hL : 0 ≤ lipC θ R := by
      obtain ⟨p, hp⟩ := hne
      have : 0 ≤ R := le_trans (norm_nonneg _) (hR _ hp)
      unfold lipC; positivity
    have h4 : |armGp θ K s - armGp θ K t| / sin θ ≤ lipC θ R / sin θ * δ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 hL)) hθ.le
    have := (abs_le.1 (h1.trans h4)).1
    linarith
  have hmono := setIntegral_mono_on (integrableOn_const (by
      rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
    (integrableOn_kθ_armGp hθ hK hne (s := Ico t (t + δ))
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)) measurableSet_Ico hpt
  rw [setIntegral_const, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul] at hmono
  nlinarith

/-- On a cell `(t − δ, t]` where `v⁻_K(α(·))` is constant,
`k_θ(f⁻(t)) δ ≤ ∫_{t−δ}^t k_θ(f⁻) + (L/s) δ²`. -/
theorem kθ_armFm_le_integral (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty) {R : ℝ}
    (hR : ∀ p ∈ K, ‖p‖ ≤ R) {t δ : ℝ} (hδ : 0 < δ)
    (hQ : ∀ s ∈ Ioc (t - δ) t, vtxM K (al θ s) = vtxM K (al θ t)) :
    kθ θ (armFm θ K t) * δ ≤
      (∫ s in Ioc (t - δ) t, kθ θ (armFm θ K s)) + lipC θ R / sin θ * δ ^ 2 := by
  have hpt : ∀ s ∈ Ioc (t - δ) t,
      kθ θ (armFm θ K t) - lipC θ R / sin θ * δ ≤ kθ θ (armFm θ K s) := by
    intro s hs'
    have h1 := abs_kθ_sub_le hθ (armFm θ K s) (armFm θ K t)
    have h2 := abs_armFm_sub_le hθ hK hne hR (hQ s hs')
    have h3 : |s - t| ≤ δ := by rw [abs_le]; constructor <;> linarith [hs'.1, hs'.2]
    have hL : 0 ≤ lipC θ R := by
      obtain ⟨p, hp⟩ := hne
      have : 0 ≤ R := le_trans (norm_nonneg _) (hR _ hp)
      unfold lipC; positivity
    have h4 : |armFm θ K s - armFm θ K t| / sin θ ≤ lipC θ R / sin θ * δ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 hL)) hθ.le
    have := (abs_le.1 (h1.trans h4)).1
    linarith
  have hmono := setIntegral_mono_on (integrableOn_const (by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (integrableOn_kθ_armFm hθ hK hne (s := Ioc (t - δ) t)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioc hpt
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul] at hmono
  nlinarith

/-! ## Covering by cells and summing the cell integrals -/

/-- The cells `(a + (j−1)δ, a + jδ]`, `0 < j < n`, that meet `(x, y]`. -/
def cellIdx (a δ x y : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 n).filter fun j => x < a + j * δ ∧ a + ((j : ℝ) - 1) * δ < y

theorem mem_cellIdx {a δ x y : ℝ} {n j : ℕ} :
    j ∈ cellIdx a δ x y n ↔ (0 < j ∧ j < n) ∧ x < a + j * δ ∧ a + ((j : ℝ) - 1) * δ < y := by
  simp [cellIdx]

/-- `(x, y]` is covered by `(x, a]`, the cells that meet it, and `(a + (n−1)δ, y]`. -/
theorem Ioc_subset_cells {a δ x y : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Ioc x y ⊆ Ioc x a ∪ (⋃ j ∈ cellIdx a δ x y n, Ioc (a + ((j : ℝ) - 1) * δ) (a + j * δ)) ∪
      Ioc (a + ((n : ℝ) - 1) * δ) y := by
  intro φ hφ
  by_cases h1 : φ ≤ a
  · exact Or.inl (Or.inl ⟨hφ.1, h1⟩)
  push Not at h1
  by_cases h2 : a + ((n : ℝ) - 1) * δ < φ
  · exact Or.inr ⟨h2, hφ.2⟩
  push Not at h2
  refine Or.inl (Or.inr ?_)
  set q := (φ - a) / δ with hq
  have hq0 : 0 < q := div_pos (by linarith) hδ
  have hqn : q ≤ (n : ℝ) - 1 := by rw [hq, div_le_iff₀ hδ]; linarith
  set j := ⌈q⌉₊ with hj
  have hj1 : q ≤ j := Nat.le_ceil q
  have hj2 : (j : ℝ) < q + 1 := Nat.ceil_lt_add_one hq0.le
  have hjpos : 0 < j := Nat.ceil_pos.2 hq0
  have hjn : j < n := by
    have : (j : ℝ) < n := by linarith
    exact_mod_cast this
  have hφ1 : φ ≤ a + j * δ := by
    have := mul_le_mul_of_nonneg_right hj1 hδ.le
    rw [hq, div_mul_cancel₀ _ hδ.ne'] at this; linarith
  have hφ2 : a + ((j : ℝ) - 1) * δ < φ := by
    have : ((j : ℝ) - 1) * δ < q * δ := mul_lt_mul_of_pos_right (by linarith) hδ
    rw [hq, div_mul_cancel₀ _ hδ.ne'] at this; linarith
  refine mem_iUnion₂.2 ⟨j, mem_cellIdx.2 ⟨⟨hjpos, hjn⟩, by linarith [hφ.1], by linarith [hφ.2]⟩,
    hφ2, hφ1⟩

/-- Summing the integrals over disjoint cells `(lo j, lo j + δ]` inside `(L, U]`. -/
theorem sum_setIntegral_cells_le {F : ℝ → ℝ} (hF0 : ∀ t, 0 ≤ F t) {δ L U : ℝ}
    {lo : ℕ → ℝ} (hlo : ∀ i j, i < j → lo i + δ ≤ lo j) (J : Finset ℕ)
    (hFi : IntegrableOn F (Ioc L U)) (hsub : ∀ j ∈ J, L ≤ lo j ∧ lo j + δ ≤ U) :
    ∑ j ∈ J, ∫ t in Ioc (lo j) (lo j + δ), F t ≤ ∫ t in Ioc L U, F t := by
  have hcell : ∀ j ∈ J, Ioc (lo j) (lo j + δ) ⊆ Ioc L U := fun j hj =>
    Ioc_subset_Ioc (hsub j hj).1 (hsub j hj).2
  rw [← integral_biUnion_finset J (fun _ _ => measurableSet_Ioc) ?_
    (fun j hj => hFi.mono_set (hcell j hj))]
  · refine setIntegral_mono_set hFi (Eventually.of_forall fun t => hF0 t) ?_
    exact Eventually.of_forall fun t ht => by
      obtain ⟨j, hj, htj⟩ := mem_iUnion₂.1 ht
      exact hcell j hj htj
  · intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.Ioc_disjoint_Ioc_of_le (hlo i j h)
    · exact (Set.Ioc_disjoint_Ioc_of_le (hlo j i h)).symm

/-- Widening `(L, U]` to `(L − e₁, U + e₂]` adds at most `(e₁ + e₂) M` to the integral of a
function `0 ≤ F ≤ M`. -/
theorem setIntegral_Ioc_widen_le {F : ℝ → ℝ} {M : ℝ} (hF0 : ∀ t, 0 ≤ F t) (hFM : ∀ t, F t ≤ M)
    (hFi : ∀ a b, IntervalIntegrable F volume a b) {L U e₁ e₂ : ℝ} (he₁ : 0 ≤ e₁)
    (he₂ : 0 ≤ e₂) :
    ∫ t in Ioc (L - e₁) (U + e₂), F t ≤ (∫ t in Ioc L U, F t) + (e₁ + e₂) * M := by
  have hM : 0 ≤ M := (hF0 0).trans (hFM 0)
  have hbd : ∀ a b, a ≤ b → (∫ t in a..b, F t) ≤ (b - a) * M := by
    intro a b hab
    have h := intervalIntegral.integral_mono_on hab (hFi a b)
      (intervalIntegrable_const (μ := volume) (c := M)) (fun t _ => hFM t)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h
  rcases le_or_gt L U with hLU | hLU
  · rw [← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hLU,
      ← intervalIntegral.integral_add_adjacent_intervals (hFi _ L) (hFi L _),
      ← intervalIntegral.integral_add_adjacent_intervals (hFi L U) (hFi U _)]
    have h1 := hbd (L - e₁) L (by linarith)
    have h2 := hbd U (U + e₂) (by linarith)
    nlinarith
  · rw [Ioc_eq_empty (not_lt.2 hLU.le), setIntegral_empty, zero_add]
    rcases le_or_gt (U + e₂) (L - e₁) with h | h
    · rw [Ioc_eq_empty (not_lt.2 h), setIntegral_empty]; positivity
    · rw [← intervalIntegral.integral_of_le h.le]
      refine (hbd _ _ h.le).trans ?_
      nlinarith

end AngledSofa.Acute.SideLimit
