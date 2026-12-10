import SofaProof.Paper.Ch18AttainCorner
import SofaProof.Teardrop.Moves
import SofaProof.Obtuse.PartialII.KappaCap

/-!
# Corollary 18.7.1, part 5: the body bounded by `Γ_{d*}` is a full set of `U_ϰ`

Let `π/2 < θ < π`, `0 < ε < γ` and `ϰ = γ − ε`. The closed curve of Section 18.4 for the
stationary data `d*`,

`Γ_{d*} : q → P⁻ → C(0) → C → V → A(0) → A → P⁺ → q(0)`,

consists of the three arcs `q`, `C`, `A` on `[0, ϰ]` (tip `V = C(ϰ) = A(0)`) and the four
segments `[q(ϰ), P⁻]` (the slide), `[P⁻, C(0)]`, `[A(ϰ), P⁺]`, `[P⁺, q(0)]` (`gammaK`). Let
`bodyK = conv Γ_{d*}`, the convex hull of the arcs and the two vertices `P±`.

* `bodyK_subset_fitsK`: for every `t ∈ [0, ϰ]` the body lies behind the two outer walls of
  `L(t, q(t))`, in the supporting half-plane `(ϱ_A e₁ + ϱ_C e₂) · (z − q(t)) ≥ 0`, in `H`, and in
  the last strip `{a₀ − 1 ≤ n · z ≤ a₀}`, `a₀ = ½ cos ε` (proof of Corollary 18.7.1).
* `bodyK_mem_classU`, `isFullU_bodyK`: `bodyK ∈ U_ϰ` and it is full (Definition 18.2.1).
* `gammaK_subset_frontier`: the curve `Γ_{d*}` lies on the boundary of the convex body; with
  `convexHull_gammaK` it bounds the body.
-/

noncomputable section

namespace AngledSofa.Obtuse.Attain

open Real Set PartialQ Filter Topology
open Teardrop (half convex_half isCompact_convexHull)
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

/-! ## The curve and the body -/

/-- `A(u)`. -/
def pA (θ ε u : ℝ) : ℝ² := !₂[Ax θ ε u, Ay θ ε u]
/-- `C(u)`. -/
def pC (θ ε u : ℝ) : ℝ² := !₂[Cx θ ε u, Cy θ ε u]
/-- `q(u)`. -/
def pq (θ ε u : ℝ) : ℝ² := !₂[qsx θ ε u, qsy θ ε u]
/-- `P⁺ = (0, ½)`. -/
def Pp : ℝ² := !₂[0, 1 / 2]
/-- `P⁻ = (−tan(ε/2), −½)`. -/
def Pm (ε : ℝ) : ℝ² := !₂[-tan (ε / 2), -(1 / 2)]

/-- The three arcs on `[0, ϰ]` and the two vertices `P±`. -/
def gensK (θ ε : ℝ) : Set ℝ² :=
  pA θ ε '' Icc 0 (kap θ ε) ∪ pC θ ε '' Icc 0 (kap θ ε) ∪ pq θ ε '' Icc 0 (kap θ ε) ∪
    {Pp, Pm ε}

/-- The closed curve `Γ_{d*}` of Section 18.4: three arcs and four segments. -/
def gammaK (θ ε : ℝ) : Set ℝ² :=
  pA θ ε '' Icc 0 (kap θ ε) ∪ pC θ ε '' Icc 0 (kap θ ε) ∪ pq θ ε '' Icc 0 (kap θ ε) ∪
    (segment ℝ (pq θ ε (kap θ ε)) (Pm ε) ∪ segment ℝ (Pm ε) (pC θ ε 0) ∪
      segment ℝ (pA θ ε (kap θ ε)) Pp ∪ segment ℝ Pp (pq θ ε 0))

/-- The convex body bounded by `Γ_{d*}`. -/
def bodyK (θ ε : ℝ) : Set ℝ² := convexHull ℝ (gensK θ ε)

@[simp] theorem pA_zero' (θ ε u : ℝ) : pA θ ε u 0 = Ax θ ε u := by simp [pA]
@[simp] theorem pA_one' (θ ε u : ℝ) : pA θ ε u 1 = Ay θ ε u := by simp [pA]
@[simp] theorem pC_zero' (θ ε u : ℝ) : pC θ ε u 0 = Cx θ ε u := by simp [pC]
@[simp] theorem pC_one' (θ ε u : ℝ) : pC θ ε u 1 = Cy θ ε u := by simp [pC]
@[simp] theorem pq_zero' (θ ε u : ℝ) : pq θ ε u 0 = qsx θ ε u := by simp [pq]
@[simp] theorem pq_one' (θ ε u : ℝ) : pq θ ε u 1 = qsy θ ε u := by simp [pq]
@[simp] theorem Pp_zero' : Pp 0 = 0 := by simp [Pp]
@[simp] theorem Pp_one' : Pp 1 = 1 / 2 := by simp [Pp]
@[simp] theorem Pm_zero' (ε : ℝ) : Pm ε 0 = -tan (ε / 2) := by simp [Pm]
@[simp] theorem Pm_one' (ε : ℝ) : Pm ε 1 = -(1 / 2) := by simp [Pm]

/-! ## The constraints -/

/-- The constraints of the proof of Corollary 18.7.1 at time `t`: the two outer walls of
`L(t, q(t))`, the supporting half-plane at `q(t)`, the strip `H` and the last strip. -/
def fitsK (θ ε t : ℝ) : Set ℝ² :=
  half (sin (θ + t)) (-cos (θ + t)) (1 + sin (θ + t) * qsx θ ε t - cos (θ + t) * qsy θ ε t) ∩
  half (sin t) (-cos t) (1 + sin t * qsx θ ε t - cos t * qsy θ ε t) ∩
  half (Qy θ ε t) (-Qx θ ε t) (Qy θ ε t * qsx θ ε t - Qx θ ε t * qsy θ ε t) ∩
  half 0 (-1) (1 / 2) ∩ half 0 1 (1 / 2) ∩
  half (-sin ε) (-cos ε) (1 - cos ε / 2) ∩ half (sin ε) (cos ε) (cos ε / 2)

theorem convex_fitsK (θ ε t : ℝ) : Convex ℝ (fitsK θ ε t) :=
  (((((((convex_half _ _ _).inter (convex_half _ _ _)).inter (convex_half _ _ _)).inter
    (convex_half _ _ _)).inter (convex_half _ _ _)).inter (convex_half _ _ _)).inter
    (convex_half _ _ _))

theorem mem_fitsK {θ ε t : ℝ} {z : ℝ²} :
    z ∈ fitsK θ ε t ↔ W1 θ ε t (z 0) (z 1) ≤ 1 ∧ W2 θ ε t (z 0) (z 1) ≤ 1 ∧
      0 ≤ NQ θ ε t (z 0) (z 1) ∧ -(1 / 2) ≤ z 1 ∧ z 1 ≤ 1 / 2 ∧
      cos ε / 2 - 1 ≤ Nz ε (z 0) (z 1) ∧ Nz ε (z 0) (z 1) ≤ cos ε / 2 := by
  simp only [fitsK, half, mem_inter_iff, mem_ofPred_eq, W1, W2, NQ, Nz]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩,
      by linarith⟩, by linarith⟩

variable {θ ε : ℝ}

namespace Std

variable (h : Std θ ε)
include h

theorem continuous_pA : Continuous (pA θ ε) := by
  have := h.continuous_Ax; have := h.continuous_Ay; unfold pA; fun_prop
theorem continuous_pC : Continuous (pC θ ε) := by
  have := h.continuous_Cx; have := h.continuous_Cy; unfold pC; fun_prop
theorem continuous_pq : Continuous (pq θ ε) := by
  have := h.continuous_qsx'; have := h.continuous_qsy'; unfold pq; fun_prop

theorem isCompact_gensK : IsCompact (gensK θ ε) :=
  (((isCompact_Icc.image h.continuous_pA).union (isCompact_Icc.image h.continuous_pC)).union
    (isCompact_Icc.image h.continuous_pq)).union ((Set.finite_singleton _).insert _).isCompact

theorem isCompact_bodyK : IsCompact (bodyK θ ε) := isCompact_convexHull h.isCompact_gensK

theorem convex_bodyK : Convex ℝ (bodyK θ ε) := convex_convexHull ℝ _

theorem Pp_mem : Pp ∈ bodyK θ ε := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
theorem Pm_mem : Pm ε ∈ bodyK θ ε := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))

/-- Every generator satisfies the constraints at every `t ∈ [0, ϰ]`. -/
theorem gensK_subset_fitsK {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) : gensK θ ε ⊆ fitsK θ ε t := by
  have hk := h.kap_mem
  rintro z (((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | hz)
  · rw [mem_fitsK]; simp only [pA_zero', pA_one']
    have := h.Ay_mem_H hu
    exact ⟨h.W1_A_le ht hu, h.W2_A_le ht hu, h.NQ_A_nonneg ht hu, this.1, this.2, h.NA_ge hu,
      h.Nz_le_of_W1 (h.W1_A_le hk hu)⟩
  · rw [mem_fitsK]; simp only [pC_zero', pC_one']
    have := h.Cy_mem_H hu
    exact ⟨h.W1_C_le ht hu, h.W2_C_le ht hu, h.NQ_C_nonneg ht hu, this.1, this.2, h.NC_ge hu,
      h.Nz_le_of_W1 (h.W1_C_le hk hu)⟩
  · rw [mem_fitsK]; simp only [pq_zero', pq_one']
    have := h.qsy_mem_H hu
    exact ⟨h.W1_q_le ht hu, h.W2_q_le ht hu, h.NQ_q_nonneg ht hu, this.1, this.2, h.Nq_ge hu,
      h.Nz_le_of_W1 (h.W1_q_le hk hu)⟩
  · rcases hz with rfl | rfl
    · rw [mem_fitsK]; simp only [Pp_zero', Pp_one']
      rw [h.Nz_Pp]
      exact ⟨h.W1_Pp_le ht, h.W2_Pp_le ht, h.NQ_Pp_nonneg ht, by norm_num, le_rfl,
        by linarith, le_rfl⟩
    · rw [mem_fitsK]; simp only [Pm_zero', Pm_one']
      rw [h.Nz_Pm]
      exact ⟨h.W1_Pm_le ht, h.W2_Pm_le ht, h.NQ_Pm_nonneg ht, le_rfl, by norm_num, le_rfl,
        by linarith⟩

/-- **The body fits** (proof of Corollary 18.7.1): for every `t ∈ [0, ϰ]` it lies in the
constraints at time `t`. -/
theorem bodyK_subset_fitsK {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) : bodyK θ ε ⊆ fitsK θ ε t :=
  convexHull_min (h.gensK_subset_fitsK ht) (convex_fitsK θ ε t)

theorem mem_fitsK_of_mem {z : ℝ²} (hz : z ∈ bodyK θ ε) {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) :
    W1 θ ε t (z 0) (z 1) ≤ 1 ∧ W2 θ ε t (z 0) (z 1) ≤ 1 ∧
      0 ≤ NQ θ ε t (z 0) (z 1) ∧ -(1 / 2) ≤ z 1 ∧ z 1 ≤ 1 / 2 ∧
      cos ε / 2 - 1 ≤ Nz ε (z 0) (z 1) ∧ Nz ε (z 0) (z 1) ≤ cos ε / 2 :=
  mem_fitsK.1 (h.bodyK_subset_fitsK ht hz)

/-! ## Membership in `U_ϰ` and fullness -/

theorem inner_e1_eq (t : ℝ) (z : ℝ²) :
    ⟪z - pq θ ε t, e1 θ t⟫ = W1 θ ε t (z 0) (z 1) := by
  rw [Sofa.inner_eq]; simp only [PiLp.sub_apply, e1_zero, e1_one, pq_zero', pq_one', W1]; ring

theorem inner_e2_eq (t : ℝ) (z : ℝ²) :
    ⟪z - pq θ ε t, e2 t⟫ = W2 θ ε t (z 0) (z 1) := by
  rw [Sofa.inner_eq]; simp only [PiLp.sub_apply, e2_zero, e2_one, pq_zero', pq_one', W2]; ring

theorem inner_e1_kap (z : ℝ²) : ⟪z, e1 θ (kap θ ε)⟫ = Nz ε (z 0) (z 1) := by
  rw [Sofa.inner_eq]; simp only [e1_zero, e1_one]
  rw [h.theta_add_kap, sin_pi_sub, cos_pi_sub, Nz]; ring

theorem bodyK_subset_LII {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) :
    bodyK θ ε ⊆ LII θ t (pq θ ε t) := by
  intro z hz
  obtain ⟨h1, h2, h3, -⟩ := h.mem_fitsK_of_mem hz ht
  refine ⟨⟨by rw [h.inner_e1_eq]; exact h1, by rw [h.inner_e2_eq]; exact h2⟩, ?_⟩
  rintro ⟨hw1, hw2⟩
  rw [h.inner_e1_eq] at hw1
  rw [h.inner_e2_eq] at hw2
  rw [NQ_eq] at h3
  have := mul_neg_of_pos_of_neg (h.rhoAK_pos ht) hw1
  have := mul_neg_of_pos_of_neg (h.rhoCK_pos ht) hw2
  linarith

theorem bodyK_subset_Hc : bodyK θ ε ⊆ Hc := fun z hz => by
  obtain ⟨-, -, -, h4, h5, -⟩ := h.mem_fitsK_of_mem hz h.zero_mem
  exact ⟨h4, h5⟩

/-- **The body belongs to `U_ϰ`** (Definition 18.2.1, proof of Corollary 18.7.1). -/
theorem bodyK_mem_classU : bodyK θ ε ∈ classU θ (kap θ ε) := by
  refine ⟨h.isCompact_bodyK, h.bodyK_subset_Hc, fun t ht => ⟨pq θ ε t, h.bodyK_subset_LII ht⟩,
    cos ε / 2, fun z hz => ?_⟩
  obtain ⟨-, -, -, -, -, h6, h7⟩ := h.mem_fitsK_of_mem hz h.zero_mem
  rw [h.inner_e1_kap]
  exact ⟨h6, h7⟩

/-- **The body is full** (Definition 18.2.1): it meets both lines `z₂ = ±½` and has width
exactly one in the direction `e₁(ϰ)`, touching both lines `Π±`. -/
theorem isFullU_bodyK : IsFullU θ (kap θ ε) (bodyK θ ε) := by
  refine ⟨⟨Pp, h.Pp_mem, Pp_one'⟩, ⟨Pm ε, h.Pm_mem, Pm_one' ε⟩, cos ε / 2, fun z hz => ?_,
    ⟨Pp, h.Pp_mem, ?_⟩, ⟨Pm ε, h.Pm_mem, ?_⟩⟩
  · obtain ⟨-, -, -, -, -, h6, h7⟩ := h.mem_fitsK_of_mem hz h.zero_mem
    rw [h.inner_e1_kap]
    exact ⟨h6, h7⟩
  · rw [h.inner_e1_kap, Pp_zero', Pp_one', h.Nz_Pp]
  · rw [h.inner_e1_kap, Pm_zero', Pm_one', h.Nz_Pm]

/-! ## The curve bounds the body -/

theorem gensK_subset_gammaK : gensK θ ε ⊆ gammaK θ ε := by
  rintro z (hz | hz)
  · exact Or.inl hz
  · rcases hz with rfl | rfl
    · exact Or.inr (Or.inr (left_mem_segment ℝ _ _))
    · exact Or.inr (Or.inl (Or.inl (Or.inl (right_mem_segment ℝ _ _))))

theorem gammaK_subset_bodyK : gammaK θ ε ⊆ bodyK θ ε := by
  have hc := h.convex_bodyK
  have hg : gensK θ ε ⊆ bodyK θ ε := subset_convexHull ℝ _
  have hA : ∀ u ∈ Icc 0 (kap θ ε), pA θ ε u ∈ bodyK θ ε := fun u hu =>
    hg (Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩)))
  have hC : ∀ u ∈ Icc 0 (kap θ ε), pC θ ε u ∈ bodyK θ ε := fun u hu =>
    hg (Or.inl (Or.inl (Or.inr ⟨u, hu, rfl⟩)))
  have hq : ∀ u ∈ Icc 0 (kap θ ε), pq θ ε u ∈ bodyK θ ε := fun u hu =>
    hg (Or.inl (Or.inr ⟨u, hu, rfl⟩))
  rintro z ((hz | hz) | (((hz | hz) | hz) | hz))
  · exact hg (Or.inl (Or.inl hz))
  · exact hg (Or.inl (Or.inr hz))
  · exact hc.segment_subset (hq _ h.kap_mem) h.Pm_mem hz
  · exact hc.segment_subset h.Pm_mem (hC _ h.zero_mem) hz
  · exact hc.segment_subset (hA _ h.kap_mem) h.Pp_mem hz
  · exact hc.segment_subset h.Pp_mem (hq _ h.zero_mem) hz

/-- The body is the convex hull of the curve `Γ_{d*}`. -/
theorem convexHull_gammaK : convexHull ℝ (gammaK θ ε) = bodyK θ ε :=
  le_antisymm (convexHull_min h.gammaK_subset_bodyK h.convex_bodyK)
    (convexHull_mono h.gensK_subset_gammaK)

end Std

/-- A point of `S` on the boundary line of a closed half-plane containing `S` is a boundary
point of `S`. -/
theorem mem_frontier_of_half {S : Set ℝ²} {α β c : ℝ} (hαβ : α ≠ 0 ∨ β ≠ 0)
    (hS : ∀ z ∈ S, α * z 0 + β * z 1 ≤ c) {p : ℝ²} (hp : p ∈ S) (hpc : α * p 0 + β * p 1 = c) :
    p ∈ frontier S := by
  refine ⟨subset_closure hp, fun hint => ?_⟩
  set w : ℝ² := !₂[α, β]
  have ht : Tendsto (fun δ : ℝ => p + δ • w) (𝓝[>] 0) (𝓝 p) := by
    have : Continuous (fun δ : ℝ => p + δ • w) := by fun_prop
    have h0 := this.tendsto 0
    simp only [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδS, hδ⟩ :=
    ((ht.eventually (mem_interior_iff_mem_nhds.1 hint)).and self_mem_nhdsWithin).exists
  have := hS _ hδS
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
  have hpos : 0 < α ^ 2 + β ^ 2 := by
    rcases hαβ with h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
  have : 0 < δ * (α ^ 2 + β ^ 2) := mul_pos hδ hpos
  nlinarith

theorem mem_frontier_of_half_ge {S : Set ℝ²} {α β c : ℝ} (hαβ : α ≠ 0 ∨ β ≠ 0)
    (hS : ∀ z ∈ S, c ≤ α * z 0 + β * z 1) {p : ℝ²} (hp : p ∈ S) (hpc : α * p 0 + β * p 1 = c) :
    p ∈ frontier S :=
  mem_frontier_of_half (α := -α) (β := -β) (c := -c) (by rcases hαβ with h | h <;> simp [h])
    (fun z hz => by linarith [hS z hz]) hp (by linarith)

/-- Every point of a segment whose ends lie on a line lies on that line. -/
theorem affine_eq_of_mem_segment {α β c : ℝ} {a b z : ℝ²} (ha : α * a 0 + β * a 1 = c)
    (hb : α * b 0 + β * b 1 = c) (hz : z ∈ segment ℝ a b) : α * z 0 + β * z 1 = c := by
  obtain ⟨s, r, hs, hr, hsr, rfl⟩ := hz
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination s * ha + r * hb + c * hsr

namespace Std

variable (h : Std θ ε)
include h

/-- **The curve `Γ_{d*}` lies on the boundary of the body**: each arc point lies on the
supporting line of its contact (Proposition 18.5.1(c)), and the four segments lie on the lines
`z₂ = ±½` and `Π±`. -/
theorem gammaK_subset_frontier : gammaK θ ε ⊆ frontier (bodyK θ ε) := by
  have hsub := h.gammaK_subset_bodyK
  have hfit := fun {z} (hz : z ∈ bodyK θ ε) {t} (ht : t ∈ Icc 0 (kap θ ε)) =>
    h.mem_fitsK_of_mem hz ht
  rintro z ((((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | (((hz | hz) | hz) | hz)))
  · -- `A(u)` lies on the outer wall `e₁(u) · (z − q(u)) = 1`.
    have hs := (h.sin_theta_add_pos hu).ne'
    refine mem_frontier_of_half (α := sin (θ + u)) (β := -cos (θ + u))
      (c := 1 + sin (θ + u) * qsx θ ε u - cos (θ + u) * qsy θ ε u) (Or.inl hs)
      (fun z hz => by have := (hfit hz hu).1; unfold W1 at this; linarith)
      (hsub (Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩)))) ?_
    have := h.W1_A_self u
    unfold W1 at this
    simp only [pA_zero', pA_one']
    linarith
  · -- `C(u)` lies on the outer wall `e₂(u) · (z − q(u)) = 1`.
    have hc := (cos_pos_of_mem_Ioo ⟨by linarith [hu.1, pi_pos], by linarith [hu.2, h.kap_lt]⟩
      : 0 < cos u).ne'
    refine mem_frontier_of_half (α := sin u) (β := -cos u)
      (c := 1 + sin u * qsx θ ε u - cos u * qsy θ ε u) (Or.inr (neg_ne_zero.2 hc))
      (fun z hz => by have := (hfit hz hu).2.1; unfold W2 at this; linarith)
      (hsub (Or.inl (Or.inl (Or.inr ⟨u, hu, rfl⟩)))) ?_
    have := h.W2_C_self u
    unfold W2 at this
    simp only [pC_zero', pC_one']
    linarith
  · -- `q(u)` lies on the line `N(u) · (z − q(u)) = 0`.
    refine mem_frontier_of_half_ge (α := -Qy θ ε u) (β := Qx θ ε u)
      (c := -Qy θ ε u * qsx θ ε u + Qx θ ε u * qsy θ ε u)
      (Or.inl (neg_ne_zero.2 (h.Qy_neg' hu).ne))
      (fun z hz => by have := (hfit hz hu).2.2.1; unfold NQ at this; linarith)
      (hsub (Or.inl (Or.inr ⟨u, hu, rfl⟩))) ?_
    simp only [pq_zero', pq_one']
  · -- The slide lies on `Π⁻ = {n · z = a₀ − 1}`.
    refine mem_frontier_of_half_ge (α := sin ε) (β := cos ε) (c := cos ε / 2 - 1)
      (Or.inr (cos_pos_of_mem_Ioo ⟨by linarith [h.hε0, pi_pos],
        by linarith [h.hε1, h.h0]⟩).ne')
      (fun z hz => (hfit hz h.zero_mem).2.2.2.2.2.1) (hsub (Or.inr (Or.inl (Or.inl
        (Or.inl hz))))) (affine_eq_of_mem_segment ?_ ?_ hz)
    · have := h.Nq_ge h.kap_mem
      have e : Nz ε (qsx θ ε (kap θ ε)) (qsy θ ε (kap θ ε)) = cos ε / 2 - 1 := by
        rw [h.Nz_eq_W1]; unfold W1; ring
      simp only [pq_zero', pq_one']; unfold Nz at e; linarith
    · have := h.Nz_Pm; simp only [Pm_zero', Pm_one']; unfold Nz at this; linarith
  · -- The lower edge lies on `z₂ = −½`.
    refine mem_frontier_of_half_ge (α := 0) (β := 1) (c := -(1 / 2)) (Or.inr one_ne_zero)
      (fun z hz => by have := (hfit hz h.zero_mem).2.2.2.1; linarith)
      (hsub (Or.inr (Or.inl (Or.inl (Or.inr hz))))) (affine_eq_of_mem_segment ?_ ?_ hz)
    · simp
    · simp only [pC_one', h.Cy_zero]; ring
  · -- The inclined upper segment lies on `Π⁺ = {n · z = a₀}`.
    refine mem_frontier_of_half (α := sin ε) (β := cos ε) (c := cos ε / 2)
      (Or.inr (cos_pos_of_mem_Ioo ⟨by linarith [h.hε0, pi_pos],
        by linarith [h.hε1, h.h0]⟩).ne')
      (fun z hz => (hfit hz h.zero_mem).2.2.2.2.2.2) (hsub (Or.inr (Or.inl (Or.inr hz))))
      (affine_eq_of_mem_segment ?_ ?_ hz)
    · simp only [pA_zero', pA_one', h.Ax_kap, h.Ay_kap]
      ring
    · simp only [Pp_zero', Pp_one']; ring
  · -- The upper edge lies on `z₂ = ½`.
    refine mem_frontier_of_half (α := 0) (β := 1) (c := 1 / 2) (Or.inr one_ne_zero)
      (fun z hz => by have := (hfit hz h.zero_mem).2.2.2.2.1; linarith)
      (hsub (Or.inr (Or.inr hz))) (affine_eq_of_mem_segment ?_ ?_ hz)
    · simp
    · simp only [pq_one', qsy_zero]; ring

end Std

end AngledSofa.Obtuse.Attain
