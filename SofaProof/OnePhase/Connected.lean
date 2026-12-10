import SofaProof.OnePhase.Reentry

/-!
# The one-phase sofa is a moving sofa (Theorem 8.1.3, first part)

For `0 < θ ≤ φ*` the set `S_θ = onePhaseSofa θ` is connected, so it is a moving sofa
(`onePhaseSofa_isMovingSofa`); the motion is the one cut out by the moving hallway
(`isMovingSofa_sofaOfArm` of `Tests.lean`).

Write `S_θ = K ∩ {no wedge}` (`mem_onePhaseSofa_iff`), with `K` the convex cap.  The corner path
`q([0, θ])` lies in `S_θ` (Lemmas 8.5.3 and 8.5.4).  Every point `p` of `S_θ` is joined to it
inside `S_θ`:

* if `p₁ ≥ 0`, by the segment from `q(0) = 0`, which no wedge meets;
* if `p₁ ≤ q₁(θ) = 2m`, by the segment from `q(θ)`, which no wedge meets;
* otherwise `p₁ = q₁(t₀)` for some `t₀`, `p` lies above `q(t₀)` (points below lie in the wedge
  `W(t₀)`), and the vertical segment from `q(t₀)` up to `p` stays in `K` and out of the wedges.
-/

noncomputable section

namespace AngledSofa

namespace OnePhase

open Real Set

section

variable {θ : ℝ}

theorem aval_combo (θ t a b x₁ y₁ x₂ y₂ : ℝ) (hab : a + b = 1) :
    aval θ t (a * x₁ + b * x₂) (a * y₁ + b * y₂) = a * aval θ t x₁ y₁ + b * aval θ t x₂ y₂ := by
  obtain rfl : b = 1 - a := by linarith
  simp only [aval]; ring

theorem bval_combo (θ t a b x₁ y₁ x₂ y₂ : ℝ) (hab : a + b = 1) :
    bval θ t (a * x₁ + b * x₂) (a * y₁ + b * y₂) = a * bval θ t x₁ y₁ + b * bval θ t x₂ y₂ := by
  obtain rfl : b = 1 - a := by linarith
  simp only [bval]; ring

theorem inCap_combo {θ a b x₁ y₁ x₂ y₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : InCap θ x₁ y₁) (h₂ : InCap θ x₂ y₂) : InCap θ (a * x₁ + b * x₂) (a * y₁ + b * y₂) := by
  obtain ⟨h₁0, h₁1, h₁t⟩ := h₁
  obtain ⟨h₂0, h₂1, h₂t⟩ := h₂
  refine ⟨by positivity, by nlinarith, fun t ht => ?_⟩
  rw [aval_combo θ t a b _ _ _ _ hab, bval_combo θ t a b _ _ _ _ hab]
  obtain ⟨e1, e2⟩ := h₁t t ht
  obtain ⟨e3, e4⟩ := h₂t t ht
  constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos ha e1,
    mul_nonpos_of_nonneg_of_nonpos hb e3, mul_nonpos_of_nonneg_of_nonpos ha e2,
    mul_nonpos_of_nonneg_of_nonpos hb e4]

/-- The cap as a subset of the plane. -/
def cap (θ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | InCap θ (p 0) (p 1)}

theorem convex_cap (θ : ℝ) : Convex ℝ (cap θ) := by
  intro p hp q hq a b ha hb hab
  simp only [cap, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  exact inCap_combo ha hb hab hp hq

theorem continuous_Q1 (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) : Continuous (Q1 θ) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_Q1 hs hc t).continuousAt

theorem continuous_Q2 (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) : Continuous (Q2 θ) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_Q2 hs hc t).continuousAt

/-- The corner path as a curve in the plane. -/
def qPath (θ t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Q1 θ t, Q2 θ t]

theorem continuous_qPath (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) : Continuous (qPath θ) := by
  have h1 := continuous_Q1 hs hc
  have h2 := continuous_Q2 hs hc
  unfold qPath
  fun_prop

theorem segment_coord {p q r : EuclideanSpace ℝ (Fin 2)} (hr : r ∈ segment ℝ p q) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ r 0 = a * p 0 + b * q 0 ∧ r 1 = a * p 1 + b * q 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hr
  exact ⟨a, b, ha, hb, hab, by simp, by simp⟩

/-- **The one-phase sofa is connected** for `0 < θ ≤ φ*`. -/
theorem isConnected_onePhaseSofa (h0 : 0 < θ) (hφ : θ ≤ φStar) :
    IsConnected (onePhaseSofa θ) := by
  have h1 : θ < π / 2 := lt_of_le_of_lt hφ φStar_lt_pi_div_two'
  have hE := exp_ge_of_le_φStar h0 hφ
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have hmem := mem_onePhaseSofa_iff h0 hs.ne' hc.ne'
  have hq : ∀ t ∈ Icc 0 θ, qPath θ t ∈ onePhaseSofa θ := fun t ht => by
    rw [hmem]
    simp only [qPath, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨inCap_Q h0 h1 ht, fun t' ht' => not_inWedge_Q h0 h1 hE ht' ht⟩
  have hq0 : qPath θ 0 = 0 := by
    ext i; fin_cases i <;> simp [qPath, Q1_zero hs.ne' hc.ne', Q2_zero hc.ne']
  have hpath : IsPreconnected (qPath θ '' Icc 0 θ) :=
    isPreconnected_Icc.image _ (continuous_qPath hs.ne' hc.ne').continuousOn
  have hpathS : qPath θ '' Icc 0 θ ⊆ onePhaseSofa θ := by
    rintro _ ⟨t, ht, rfl⟩; exact hq t ht
  have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ qPath θ '' Icc 0 θ :=
    ⟨0, ⟨le_rfl, h0.le⟩, hq0⟩
  have hcapq : ∀ t ∈ Icc 0 θ, qPath θ t ∈ cap θ := fun t ht => by
    simp only [cap, mem_ofPred_eq, qPath, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact inCap_Q h0 h1 ht
  refine ⟨⟨0, hpathS h0mem⟩, isPreconnected_of_forall 0 fun p hp => ?_⟩
  have hp' := (hmem p).mp hp
  have hpcap : p ∈ cap θ := hp'.1
  have hp1 : 0 ≤ p 1 := hp'.1.1
  -- a segment from a point of the path, all of whose points avoid the wedges, lies in the sofa
  have hseg : ∀ t ∈ Icc 0 θ, (∀ r ∈ segment ℝ (qPath θ t) p, ∀ t' ∈ Icc 0 θ,
      ¬ InWedge θ t' (r 0) (r 1)) → segment ℝ (qPath θ t) p ⊆ onePhaseSofa θ :=
    fun t ht hw r hr => (hmem r).mpr
      ⟨(convex_cap θ).segment_subset (hcapq t ht) hpcap hr, hw r hr⟩
  have hunion : ∀ t ∈ Icc 0 θ, (∀ r ∈ segment ℝ (qPath θ t) p, ∀ t' ∈ Icc 0 θ,
      ¬ InWedge θ t' (r 0) (r 1)) →
      ∃ u, u ⊆ onePhaseSofa θ ∧ 0 ∈ u ∧ p ∈ u ∧ IsPreconnected u := fun t ht hw =>
    ⟨qPath θ '' Icc 0 θ ∪ segment ℝ (qPath θ t) p, union_subset hpathS (hseg t ht hw),
      Or.inl h0mem, Or.inr (right_mem_segment ℝ _ _),
      hpath.union (qPath θ t) ⟨t, ht, rfl⟩ (left_mem_segment ℝ _ _)
        (convex_segment _ _).isPreconnected⟩
  have hθmem : θ ∈ Icc 0 θ := ⟨h0.le, le_rfl⟩
  have h0mem' : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, h0.le⟩
  rcases le_total 0 (p 0) with hpos | hneg
  · -- to the right of `q(0)`
    refine hunion 0 h0mem' fun r hr t' ht' => ?_
    obtain ⟨a, b, ha, hb, -, e0, e1⟩ := segment_coord hr
    simp only [qPath, Q1_zero hs.ne' hc.ne', Q2_zero hc.ne', PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e0 e1
    exact not_inWedge_right h0 h1 hE ht' (by rw [e0]; positivity) (by rw [e1]; positivity)
  rcases le_total (p 0) (2 * m θ) with hleft | hmid
  · -- to the left of `q(θ)`
    refine hunion θ hθmem fun r hr t' ht' => ?_
    obtain ⟨a, b, ha, hb, hab, e0, e1⟩ := segment_coord hr
    simp only [qPath, Q1_self hs.ne' hc.ne', Q2_self hs.ne' hc.ne', PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e0 e1
    refine not_inWedge_left h0 h1 hE ht' ?_ (by rw [e1]; positivity)
    rw [e0]; nlinarith
  · -- above a point of the path
    have hivt := intermediate_value_Icc' h0.le (continuous_Q1 hs.ne' hc.ne').continuousOn
    rw [Q1_zero hs.ne' hc.ne', Q1_self hs.ne' hc.ne'] at hivt
    obtain ⟨t₀, ht₀, hQ⟩ := hivt ⟨hmid, hneg⟩
    have habove : Q2 θ t₀ ≤ p 1 := by
      by_contra hlt
      exact hp'.2 t₀ ht₀ (hQ ▸ inWedge_below h0 h1 ht₀ (not_le.mp hlt))
    refine hunion t₀ ht₀ fun r hr t' ht' => ?_
    obtain ⟨a, b, ha, hb, hab, e0, e1⟩ := segment_coord hr
    simp only [qPath, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at e0 e1
    have e0' : r 0 = Q1 θ t₀ := by rw [e0, hQ]; linear_combination (p 0) * hab
    have e1' : r 1 = Q2 θ t₀ + b * (p 1 - Q2 θ t₀) := by
      rw [e1]; linear_combination (Q2 θ t₀) * hab
    rw [e0', e1']
    exact not_inWedge_up h1 ht' (mul_nonneg hb (by linarith)) (not_inWedge_Q h0 h1 hE ht' ht₀)

theorem continuousOn_pathOfArm (h0 : 0 < θ) (h1 : θ < π / 2) :
    ContinuousOn (pathOfArm θ (onePhaseArm θ)) (Icc 0 θ) := by
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have hY1 : Continuous (Y1 θ) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_Y1 hs.ne' hc.ne' t).continuousAt
  have hY2 : Continuous (Y2 θ) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_Y2 hs.ne' hc.ne' t).continuousAt
  have e : pathOfArm θ (onePhaseArm θ) = fun t =>
      !₂[Y1 θ t * cos (-t) - Y2 θ t * sin (-t), Y1 θ t * sin (-t) + Y2 θ t * cos (-t)] -
        !₂[tan (θ / 2), 1] := by
    funext t
    rw [pathOfArm, outerCorner_eq hs.ne' hc.ne', rotation_apply_coord, Real.Angle.cos_coe,
      Real.Angle.sin_coe]
  rw [e]
  exact Continuous.continuousOn (by fun_prop)

/-- **Theorem 8.1.3 (first part): the one-phase sofa is a moving sofa** for `0 < θ ≤ φ*`. -/
theorem onePhaseSofa_isMovingSofa (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ φStar) :
    ∃ m, IsMovingSofa θ (onePhaseSofa θ) m :=
  isMovingSofa_sofaOfArm h0.le
    (continuousOn_pathOfArm h0 (lt_of_le_of_lt h1 φStar_lt_pi_div_two'))
    (isConnected_onePhaseSofa h0 h1)

end

end OnePhase

end AngledSofa
