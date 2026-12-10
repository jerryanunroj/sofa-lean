import SofaProof.ThreeSofa.Identity

/-!
# The horizontal slices of the three-phase sofa (Lemma 13.3.2, Section 16.5.1)

* `cap_iff`: the cap `K` (the part of the strip inside every outer wall) has the slices
  `[c_β₁(σ(y)), 2x₀ - c_β₁(σ(y))]`, where `σ(y)` is the time at which `c_β` has height `y`;
* `SweptNiche`: the statement of Section 16.5.1 that, above the floor, the open wedges sweep
  out exactly the niche bounded by the tails `E_D`, their reflections and the core;
* `mem_iff`: hence the slices of `G_θ`.
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set MeasureTheory

set_option linter.unusedSectionVars false

theorem invFunOn_spec {f : ℝ → ℝ} {s : Set ℝ} {y : ℝ} (h : y ∈ f '' s) :
    Function.invFunOn f s y ∈ s ∧ f (Function.invFunOn f s y) = y :=
  ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

/-- **The swept niche** (Section 16.5.1, the identity `N(K) ∩ {p₂ ≥ 0} = N ∪ b°` for the
three-phase family): a point of the closed strip lies in some open wedge `W(t)`
(`A_t < -1` and `B_t < -1`) if and only if it lies in the open niche, i.e. below the height
`H = q₂(θ/2)` and strictly between the left niche boundary `Ln` (the tail `E_D`, then the
right half of the core) and its reflection. -/
def SweptNiche (θ t₁ : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ y → y ≤ 1 →
    ((∃ t ∈ Icc 0 θ, aW θ (threePhaseArm θ t₁) t x y < -1 ∧
        bW θ (threePhaseArm θ t₁) t x y < -1) ↔
      (y < Hn θ t₁ ∧ Ln θ t₁ y < x ∧ x < 2 * x0 θ t₁ - Ln θ t₁ y))

namespace Hyp

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
include H

/-- `B_t` through the contact point `c_β(min t ψ)`. -/
theorem bW_eq_c {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    bW θ (threePhaseArm θ t₁) t x y =
      -((x - cx θ t₁ (min t (θ - t₁))) * sin t) + (y - cy θ t₁ (min t (θ - t₁))) * cos t := by
  have e : bW θ (threePhaseArm θ t₁) t x y =
      -((x - Cb0 θ (threePhaseArm θ t₁) t) * sin t) + (y - Cb1 θ (threePhaseArm θ t₁) t) * cos t := by
    rw [bW, Cb0, Cb1]; ring
  rw [e]
  rcases le_total t (θ - t₁) with h | h
  · rw [min_eq_left h, H.cx_eq ht h, H.cy_eq ht h]
  · rw [min_eq_right h, (H.Cb_const h).1, (H.Cb_const h).2, H.cx_eq H.psi_pos.le le_rfl,
      H.cy_eq H.psi_pos.le le_rfl]

/-- **The outer arc supports the cap** (Lemma 13.2.4(b)): `B_t(c_β(r)) ≤ 0`. -/
theorem bW_c_le {t r : ℝ} (ht : t ∈ Icc 0 θ) (hr : r ∈ Icc 0 (θ - t₁)) (h1 : 0 < G1 θ t₁)
    (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁) :
    bW θ (threePhaseArm θ t₁) t (cx θ t₁ r) (cy θ t₁ r) ≤ 0 := by
  rw [H.bW_eq_c ht.1]
  set u0 := min t (θ - t₁) with hu0
  have hu00 : 0 ≤ u0 := le_min ht.1 H.psi_pos.le
  have hu0t : u0 ≤ t := min_le_left _ _
  have hu0ψ : u0 ≤ θ - t₁ := min_le_right _ _
  set φ := fun r => -((cx θ t₁ r - cx θ t₁ u0) * sin t) + (cy θ t₁ r - cy θ t₁ u0) * cos t
  have hφ : ∀ r, HasDerivAt φ (rho θ t₁ r * sin (t - r)) r := fun r => by
    have := (((H.hasDerivAt_cx r).sub_const (cx θ t₁ u0)).mul_const (sin t)).neg.add
      (((H.hasDerivAt_cy r).sub_const (cy θ t₁ u0)).mul_const (cos t))
    exact this.congr_deriv (by rw [sin_sub]; ring)
  have hφ0 : φ u0 = 0 := by simp [φ]
  show φ r ≤ 0
  rcases le_total r u0 with h | h
  · have := monotoneOn_of_hasDerivAt hφ (a := r) (b := u0) (fun u hu => by
      have := H.rho_ge_half h1 h1' h2 (r := u) (by linarith [hu.2])
      have := sin_nonneg_of_nonneg_of_le_pi (x := t - u) (by linarith [hu.2])
        (by linarith [hu.1, hr.1, ht.2, H.lt])
      nlinarith) ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    linarith
  · rcases le_total t (θ - t₁) with htψ | htψ
    · have hu : u0 = t := min_eq_left htψ
      have := antitoneOn_of_hasDerivAt hφ (a := u0) (b := r) (fun u hu' => by
        have := H.rho_ge_half h1 h1' h2 (r := u) (by linarith [hu'.2, hr.2])
        have : sin (t - u) ≤ 0 := by
          have := sin_nonneg_of_nonneg_of_le_pi (x := u - t) (by linarith [hu'.1])
            (by linarith [hu'.2, hr.2, H.psi_lt_pi, ht.1])
          rw [← neg_sub, sin_neg]; linarith
        nlinarith) ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
      linarith
    · have hu : u0 = θ - t₁ := min_eq_right htψ
      have : r = u0 := le_antisymm (hr.2.trans hu.ge) h
      rw [this, hφ0]

/-- From the `β`-wall inequalities, `x` is right of the left end of the cap slice. -/
theorem Lc_le_of {x y : ℝ} (hy : y ∈ Icc 0 1) (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1)
    (h2 : T2 θ t₁) (h : ∀ t ∈ Icc 0 θ, bW θ (threePhaseArm θ t₁) t x y ≤ 0) :
    Lc θ t₁ y ≤ x := by
  rw [← H.image_cy h1 h1' h2] at hy
  obtain ⟨hr, hry⟩ := invFunOn_spec hy
  rw [Lc]
  set r := Function.invFunOn (cy θ t₁) (Icc 0 (θ - t₁)) y
  have hrθ : r ∈ Icc 0 θ := ⟨hr.1, by linarith [hr.2, H.t1_pos]⟩
  have hb := h r hrθ
  rw [H.bW_eq_c hr.1, min_eq_left hr.2, hry, sub_self, zero_mul, add_zero] at hb
  rcases hr.1.lt_or_eq with hr0 | hr0
  · have := sin_pos_of_pos_of_lt_pi hr0 (hr.2.trans_lt H.psi_lt_pi)
    nlinarith
  · -- `r = 0`, `y = 1`: approach `t → 0⁺`
    rw [← hr0] at hry ⊢
    rw [H.cy_zero] at hry
    by_contra hlt
    push Not at hlt
    have hev := H.continuous_cx.continuousAt (x := 0) |>.eventually (lt_mem_nhds hlt)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set t := min (ε / 2) (min (π / 4) ((θ - t₁) / 2))
    have ht0 : 0 < t := lt_min (by linarith) (lt_min (by linarith [pi_pos]) (by linarith [H.psi_pos]))
    have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have htπ : t ≤ π / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have htψ : t ≤ θ - t₁ := ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith [H.psi_pos])
    have hx : x < cx θ t₁ t := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htε)
    have hb' := h t ⟨ht0.le, by linarith [H.t1_pos]⟩
    rw [H.bW_eq_c ht0.le, min_eq_left htψ, ← hry] at hb'
    have hcy : cy θ t₁ t ≤ 1 := by
      have := (H.cy_strictAnti h1 h1' h2).antitoneOn ⟨le_rfl, H.psi_pos.le⟩ ⟨ht0.le, htψ⟩ ht0.le
      rwa [H.cy_zero] at this
    have hs := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
    have hc := cos_nonneg_of ht0.le (by linarith [pi_pos])
    nlinarith

/-- **The cap** (Lemma 13.3.2): inside every outer wall ⟺ between the two outer arcs. -/
theorem cap_iff {x y : ℝ} (hy : y ∈ Icc 0 1) (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1)
    (h2 : T2 θ t₁) :
    (∀ t ∈ Icc 0 θ, aW θ (threePhaseArm θ t₁) t x y ≤ 0 ∧ bW θ (threePhaseArm θ t₁) t x y ≤ 0) ↔
      Lc θ t₁ y ≤ x ∧ x ≤ 2 * x0 θ t₁ - Lc θ t₁ y := by
  have hrefl : ∀ t ∈ Icc 0 θ, ∀ x, aW θ (threePhaseArm θ t₁) t x y =
      bW θ (threePhaseArm θ t₁) (θ - t) (2 * x0 θ t₁ - x) y := fun t _ x =>
    (bW_reflect H.continuous_arm t x y).symm
  constructor
  · intro h
    refine ⟨H.Lc_le_of hy h1 h1' h2 fun t ht => (h t ht).2, ?_⟩
    have := H.Lc_le_of (x := 2 * x0 θ t₁ - x) hy h1 h1' h2 fun t ht => by
      have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have := (h (θ - t) ht').1
      rwa [hrefl _ ht', sub_sub_cancel] at this
    linarith
  · rintro ⟨hl, hr⟩
    rw [← H.image_cy h1 h1' h2] at hy
    obtain ⟨hr', hry⟩ := invFunOn_spec hy
    have key : ∀ x', Lc θ t₁ y ≤ x' → ∀ t ∈ Icc 0 θ, bW θ (threePhaseArm θ t₁) t x' y ≤ 0 := by
      intro x' hx' t ht
      have hb := H.bW_c_le ht hr' h1 h1' h2
      rw [hry] at hb
      rw [H.bW_eq_c ht.1] at hb ⊢
      have := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans H.lt.le)
      rw [Lc] at hx'
      nlinarith
    intro t ht
    have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨?_, key x hl t ht⟩
    rw [hrefl t ht]
    exact key _ (by linarith) _ ht'

/-- **The sofa is the cap minus the open wedges** (Definition 13.2.1 with Lemma 13.3.2). -/
theorem mem_iff (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁) (x y : ℝ) :
    !₂[x, y] ∈ threePhaseSofa θ t₁ ↔ (0 ≤ y ∧ y ≤ 1) ∧
      (Lc θ t₁ y ≤ x ∧ x ≤ 2 * x0 θ t₁ - Lc θ t₁ y) ∧
      ¬ ∃ t ∈ Icc 0 θ, aW θ (threePhaseArm θ t₁) t x y < -1 ∧
        bW θ (threePhaseArm θ t₁) t x y < -1 := by
  rw [threePhaseSofa, mem_sofaOfArm_iff' H.θ_pos.le H.sin_ne H.continuous_arm]
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨hy, (H.cap_iff hy h1 h1' h2).1 fun t ht => ⟨(h t ht).1, (h t ht).2.1⟩, ?_⟩
    rintro ⟨t, ht, ha, hb⟩
    rcases (h t ht).2.2 with h' | h' <;> linarith
  · rintro ⟨hy, hc, hn⟩
    have hc' := (H.cap_iff hy h1 h1' h2).2 hc
    refine ⟨hy, fun t ht => ⟨(hc' t ht).1, (hc' t ht).2, ?_⟩⟩
    by_contra hcon
    push Not at hcon
    exact hn ⟨t, ht, hcon.2, hcon.1⟩

/-- **The slices of `G_θ`**, from the swept niche. -/
theorem mem_iff_of_swept (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁)
    (hN : SweptNiche θ t₁) (x y : ℝ) :
    !₂[x, y] ∈ threePhaseSofa θ t₁ ↔ (0 ≤ y ∧ y ≤ 1) ∧
      (Lc θ t₁ y ≤ x ∧ x ≤ 2 * x0 θ t₁ - Lc θ t₁ y) ∧
      ¬ (y < Hn θ t₁ ∧ Ln θ t₁ y < x ∧ x < 2 * x0 θ t₁ - Ln θ t₁ y) := by
  rw [H.mem_iff h1 h1' h2]
  constructor
  · rintro ⟨hy, hc, hn⟩
    exact ⟨hy, hc, by rwa [← hN x y hy.1 hy.2]⟩
  · rintro ⟨hy, hc, hn⟩
    exact ⟨hy, hc, by rwa [hN x y hy.1 hy.2]⟩

variable (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁)
include h1 h1' h2

theorem Lc_spec {y : ℝ} (hy : y ∈ Icc 0 1) :
    ∃ r ∈ Icc 0 (θ - t₁), cy θ t₁ r = y ∧ Lc θ t₁ y = cx θ t₁ r := by
  rw [← H.image_cy h1 h1' h2] at hy
  exact ⟨_, (invFunOn_spec hy).1, (invFunOn_spec hy).2, rfl⟩

theorem Ln_tail {y : ℝ} (hy : y ∈ Icc 0 (qy θ t₁ (θ - t₁))) :
    ∃ τ ∈ Icc 0 (θ - t₁), ey θ t₁ τ = y ∧ Ln θ t₁ y = ex θ t₁ τ := by
  have hy' := hy
  rw [← H.image_ey h1 h1' h2] at hy'
  exact ⟨_, (invFunOn_spec hy').1, (invFunOn_spec hy').2, if_pos hy.2⟩

theorem Ln_core {y : ℝ} (hy : y ∈ Ioc (qy θ t₁ (θ - t₁)) (Hn θ t₁)) :
    ∃ κ ∈ Icc (θ / 2) (θ - t₁), qy θ t₁ κ = y ∧ Ln θ t₁ y = qx θ t₁ κ := by
  have hy' : y ∈ qy θ t₁ '' Icc (θ / 2) (θ - t₁) := by
    rw [H.image_qy h1 h1' h2]; exact ⟨hy.1.le, hy.2⟩
  exact ⟨_, (invFunOn_spec hy').1, (invFunOn_spec hy').2, if_neg (not_le.2 hy.1)⟩

theorem qy_psi_le_Hn : qy θ t₁ (θ - t₁) ≤ Hn θ t₁ :=
  (H.qy_strictAnti h1).antitoneOn ⟨le_rfl, by linarith [H.t1_lt]⟩
    ⟨by linarith [H.t1_lt], le_rfl⟩ (by linarith [H.t1_lt])

variable (hW : 1 - sin (θ - t₁) ≤ sin t₁ / 2)
include hW

theorem Lc_le_cx0 {y : ℝ} (hy : y ∈ Icc 0 1) : Lc θ t₁ y ≤ cx θ t₁ 0 := by
  obtain ⟨r, hr, -, e⟩ := H.Lc_spec h1 h1' h2 hy
  rw [e]; exact H.cx_le_cx0 h1 h1' h2 hW hr.1 hr.2

theorem cx0_le_Ln {y : ℝ} (hy : y ∈ Icc 0 (Hn θ t₁)) : cx θ t₁ 0 ≤ Ln θ t₁ y := by
  rcases le_or_gt y (qy θ t₁ (θ - t₁)) with h | h
  · obtain ⟨τ, hτ, -, e⟩ := H.Ln_tail h1 h1' h2 ⟨hy.1, h⟩
    rw [e]; exact H.cx0_le_ex h1 h1' h2 hW hτ.1 hτ.2
  · obtain ⟨κ, hκ, -, e⟩ := H.Ln_core h1 h1' h2 ⟨h, hy.2⟩
    rw [e]; exact H.cx0_le_qx h1 h1' h2 hW hκ.1 hκ.2

omit hW in
theorem Ln_le_x0 {y : ℝ} (hy : y ∈ Icc 0 (Hn θ t₁)) : Ln θ t₁ y ≤ x0 θ t₁ := by
  rcases le_or_gt y (qy θ t₁ (θ - t₁)) with h | h
  · obtain ⟨τ, hτ, -, e⟩ := H.Ln_tail h1 h1' h2 ⟨hy.1, h⟩
    rw [e]; exact H.ex_le_x0 h1 h1' h2 hτ.1 hτ.2
  · obtain ⟨κ, hκ, -, e⟩ := H.Ln_core h1 h1' h2 ⟨h, hy.2⟩
    rw [e]; exact H.qx_le_x0 h1 h1' h2 hκ.1 hκ.2

theorem cx0_le_x0 : cx θ t₁ 0 ≤ x0 θ t₁ := by
  have := H.ex_le_x0 h1 h1' h2 (τ := 0) le_rfl H.psi_pos.le
  rwa [H.ex_zero] at this

end Hyp

end AngledSofa.ThreeSofa
