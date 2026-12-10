import SofaProof.Obtuse.PatternI.R2093CAbs
import SofaProof.Obtuse.GobtuseMem
import SofaProof.ThreeSofa.Connected
import SofaProof.ThreeSofa.Niche
import SofaProof.ThreeSofa.Assembly3

/-!
# The contacts of the three-phase sofa (proof of Lemma 20.9.3 on `[θ₂, θc]`)

For a three-phase datum `(θ, t₁)` with `ψ = θ − t₁`, we build the `β`-contact family
`BetaFamily` of `R2093CAbs.lean`.

* The contact path is the outer arc `c_β(t) = (cx t, cy t)` on `[0, ψ]`. It ends at the floor
  vertex `c_β(ψ)`.
* **Tail contacts**, `0 < t < t₁`: `(c_β(t), E_D(t))`, with `W = σ(c_β(ψ))`. The strict
  inequality is `A_{E_D(t)}(t) = −s² G(t) < 0`, by the tail sign `G > 0` on phase I. This is
  the reflected form of the tail step in the proof of Lemma 20.9.3.
* **Core contacts**, `t₁ < t < ψ`: `(c_β(t), q(t))`, with `W = c_α(t) = σ(c_β(θ − t))`. The
  points `q(t + h)`, `h ↓ 0`, satisfy `A_{q(t+h)}(t) < 0`, because
  `q'(t) · u_α(t) = −s F(t) < 0` (the reflected Lemma 19.3.3(a)). Here `F > 0` on the open
  core, from (13.12).
* **Cover**: the core intervals `(c_β₁(t), q₁(t))` cover `(c_β₁(π/2), x₀]`, because
  `q₁'(θ/2) < 0` (Lemma 13.2.4(b)). The leftmost abscissa of `G_θ` is `c_β₁(π/2)`.

Membership in `G_θ` uses the slice description `ThreeSofa.Hyp.mem_iff_of_swept`
(Lemma 13.3.2 with the swept niche of Section 16.5.1).

## Main statements

* `three_betaFamily`: the `β`-contact family of the three-phase sofa.
* `gContacts_three`: `GContacts θ` for `θ₂ ≤ θ ≤ θc`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.R2093

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.ThreeSofa
  Filter Topology
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

/-! ## Derivative signs -/

theorem eventually_neg_right {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) (h0 : g t = 0)
    (hneg : g' < 0) : ∀ᶠ s in 𝓝[>] t, g s < 0 := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 hg
  have h2 : Tendsto (slope g t) (𝓝[>] t) (𝓝 g') :=
    h1.mono_left (nhdsWithin_mono _ fun s hs => ne_of_gt hs)
  filter_upwards [h2.eventually (Iio_mem_nhds hneg), self_mem_nhdsWithin] with s hs hst
  rw [slope_def_field, h0, sub_zero] at hs
  have : 0 < s - t := sub_pos.2 hst
  by_contra hc; push Not at hc
  exact absurd hs (not_lt.2 (div_nonneg hc this.le))

theorem eventually_pos_left {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) (h0 : g t = 0)
    (hneg : g' < 0) : ∀ᶠ s in 𝓝[<] t, 0 < g s := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 hg
  have h2 : Tendsto (slope g t) (𝓝[<] t) (𝓝 g') :=
    h1.mono_left (nhdsWithin_mono _ fun s hs => ne_of_lt hs)
  filter_upwards [h2.eventually (Iio_mem_nhds hneg), self_mem_nhdsWithin] with s hs hst
  rw [slope_def_field, h0, sub_zero] at hs
  have : s - t < 0 := sub_neg.2 hst
  by_contra hc; push Not at hc
  exact absurd hs (not_lt.2 (div_nonneg_of_nonpos hc this.le))

/-- The intermediate value step of the cover: if `L < R` on `[a, b]`, `y < R(a)` and
`L(b) < y`, then `L(t) < y < R(t)` for some `t ∈ [a, b]`. -/
theorem exists_between_of_cont {L R : ℝ → ℝ} (hL : Continuous L) (hR : Continuous R) {a b : ℝ}
    (hab : a ≤ b) (hLR : ∀ t ∈ Icc a b, L t < R t) {y : ℝ} (ha : y < R a) (hb : L b < y) :
    ∃ t ∈ Icc a b, L t < y ∧ y < R t := by
  have hc := isPreconnected_Icc (a := a) (b := b)
  obtain ⟨t, ht, h1, h2⟩ := hc {t | y < R t} {t | L t < y} (isOpen_lt continuous_const hR)
    (isOpen_lt hL continuous_const)
    (fun t ht => by
      by_cases h : L t < y
      · exact Or.inr h
      · exact Or.inl (show y < R t by push Not at h; linarith [hLR t ht]))
    ⟨a, ⟨le_rfl, hab⟩, ha⟩ ⟨b, ⟨hab, le_rfl⟩, hb⟩
  exact ⟨t, ht, h2, h1⟩

/-! ## Inner products in coordinates -/

theorem inner_sub_be (θ : ℝ) (f : ℝ → ℝ) (t x y x' y' : ℝ) :
    ⟪!₂[x, y] - !₂[x', y'], nv (-t)⟫ = bW θ f t x y - bW θ f t x' y' := by
  simp only [inner_nv, bW, PiLp.sub_apply, sin_neg, cos_neg]; simp; ring

theorem inner_sub_al (θ : ℝ) (f : ℝ → ℝ) (t x y x' y' : ℝ) :
    ⟪!₂[x, y] - !₂[x', y'], nv (θ - t)⟫ = aW θ f t x y - aW θ f t x' y' := by
  simp only [inner_nv, aW, PiLp.sub_apply]; simp; ring

namespace Three

variable {θ t₁ : ℝ} (H : Hyp θ t₁) (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁)
  (hW : 1 - sin (θ - t₁) ≤ sin t₁ / 2) (hN : SweptNiche θ t₁) (hG0 : 0 < GG θ t₁ 0)
include H h1 h1' h2 hW hN hG0

/-- The outer contact point `c_β(t)`. -/
abbrev cpt (θ t₁ t : ℝ) : ℝ² := !₂[cx θ t₁ t, cy θ t₁ t]

/-! ## Membership -/

theorem mem_c {r : ℝ} (hr : r ∈ Icc 0 (θ - t₁)) : cpt θ t₁ r ∈ threePhaseSofa θ t₁ := by
  rw [H.mem_iff_of_swept h1 h1' h2 hN]
  have hy : cy θ t₁ r ∈ Icc (0 : ℝ) 1 := by
    rw [← H.image_cy h1 h1' h2]; exact ⟨r, hr, rfl⟩
  have hL := H.Lc_cy h1 h1' h2 hW hN hr
  have hc0 := H.cx_le_cx0 h1 h1' h2 hW hr.1 hr.2
  have hx0 := H.cx0_le_x0 h1 h1' h2 hW
  refine ⟨hy, ⟨by rw [hL], by rw [hL]; linarith⟩, fun ⟨c1, c2, _⟩ => ?_⟩
  have := H.cx0_le_Ln h1 h1' h2 hW (y := cy θ t₁ r) ⟨hy.1, c1.le⟩
  linarith

theorem mem_e {τ : ℝ} (hτ : τ ∈ Icc 0 (θ - t₁)) :
    !₂[ex θ t₁ τ, ey θ t₁ τ] ∈ threePhaseSofa θ t₁ := by
  rw [H.mem_iff_of_swept h1 h1' h2 hN]
  have hy : ey θ t₁ τ ∈ Icc 0 (qy θ t₁ (θ - t₁)) := by
    rw [← H.image_ey h1 h1' h2]; exact ⟨τ, hτ, rfl⟩
  have hqH := H.qy_psi_le_Hn h1 h1' h2
  have hH1 := H.Hn_le_one h1 h1' h2
  have hy1 : ey θ t₁ τ ∈ Icc (0 : ℝ) 1 := ⟨hy.1, by linarith [hy.2]⟩
  have hLc := H.Lc_le_cx0 h1 h1' h2 hW hy1
  have hce := H.cx0_le_ex h1 h1' h2 hW hτ.1 hτ.2
  have hex := H.ex_le_x0 h1 h1' h2 hτ.1 hτ.2
  have hx0 := H.cx0_le_x0 h1 h1' h2 hW
  refine ⟨hy1, ⟨by linarith, by linarith⟩, fun ⟨_, c2, _⟩ => ?_⟩
  obtain ⟨τ', hτ', he, hLn⟩ := H.Ln_tail h1 h1' h2 hy
  have : τ' = τ := (H.ey_strictMono h1 h1' h2).injOn hτ' hτ he
  rw [hLn, this] at c2
  exact lt_irrefl _ c2

theorem mem_q_right {κ : ℝ} (hκ : κ ∈ Icc (θ / 2) (θ - t₁)) :
    !₂[qx θ t₁ κ, qy θ t₁ κ] ∈ threePhaseSofa θ t₁ := by
  rw [H.mem_iff_of_swept h1 h1' h2 hN]
  have hθ := H.θ_pos
  have ht1 := H.t1_pos
  have hpos := H.qy_pos h1 hG0 (t := κ) ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  have hle := H.qy_le_Hn h1 hG0 (t := κ) ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  have hH1 := H.Hn_le_one h1 h1' h2
  have hy1 : qy θ t₁ κ ∈ Icc (0 : ℝ) 1 := ⟨hpos.le, by linarith⟩
  have hLc := H.Lc_le_cx0 h1 h1' h2 hW hy1
  have hcq := H.cx0_le_qx h1 h1' h2 hW hκ.1 hκ.2
  have hqx := H.qx_le_x0 h1 h1' h2 hκ.1 hκ.2
  have hx0 := H.cx0_le_x0 h1 h1' h2 hW
  refine ⟨hy1, ⟨by linarith, by linarith⟩, fun ⟨_, c2, _⟩ => ?_⟩
  have hψ : θ / 2 ≤ θ - t₁ := by linarith [H.t1_lt]
  have hanti := H.qy_strictAnti h1
  rcases le_or_gt (qy θ t₁ κ) (qy θ t₁ (θ - t₁)) with h | h
  · -- `κ = ψ`
    have hκψ : κ = θ - t₁ := by
      by_contra hne
      have hlt : κ < θ - t₁ := lt_of_le_of_ne hκ.2 hne
      have := hanti hκ ⟨hψ, le_rfl⟩ hlt
      linarith
    obtain ⟨τ', hτ', he, hLn⟩ := H.Ln_tail h1 h1' h2 (y := qy θ t₁ κ) ⟨hpos.le, h⟩
    rw [hκψ, H.qy_psi] at he
    have : τ' = θ - t₁ := (H.ey_strictMono h1 h1' h2).injOn hτ' ⟨by linarith, le_rfl⟩ he
    rw [hLn, this, hκψ, ← H.qx_psi] at c2
    exact lt_irrefl _ c2
  · obtain ⟨κ', hκ', he, hLn⟩ := H.Ln_core h1 h1' h2 (y := qy θ t₁ κ) ⟨h, hle⟩
    have : κ' = κ := hanti.injOn hκ' hκ he
    rw [hLn, this] at c2
    exact lt_irrefl _ c2

theorem mem_reflect' {p : ℝ²} (hp : p ∈ threePhaseSofa θ t₁) :
    refl (x0 θ t₁) p ∈ threePhaseSofa θ t₁ := by
  rw [eq_vec2 p] at hp
  exact H.mem_reflect h1 h1' h2 hW hN hp

theorem mem_q {κ : ℝ} (hκ : κ ∈ Icc t₁ (θ - t₁)) :
    !₂[qx θ t₁ κ, qy θ t₁ κ] ∈ threePhaseSofa θ t₁ := by
  rcases le_total (θ / 2) κ with h | h
  · exact mem_q_right H h1 h1' h2 hW hN hG0 ⟨h, hκ.2⟩
  · have hm := mem_q_right H h1 h1' h2 hW hN hG0 (κ := θ - κ) ⟨by linarith, by linarith [hκ.1]⟩
    have := mem_reflect' H h1 h1' h2 hW hN hG0 hm
    have e : refl (x0 θ t₁) !₂[qx θ t₁ (θ - κ), qy θ t₁ (θ - κ)] =
        !₂[qx θ t₁ κ, qy θ t₁ κ] := by
      ext i; fin_cases i
      · simp [H.qx_sym]
      · simp [H.qy_sym]
    rwa [e] at this

/-! ## The sign of `F` on the open core -/

theorem FF_pos_core {t : ℝ} (ht : t ∈ Ioo t₁ (θ - t₁)) : 0 < FF θ t₁ t := by
  rcases le_total (θ / 2) t with hm | hm
  · exact H.FF_right_pos h1 hm ht.2.le
  rw [H.FF_mid ht.1.le ht.2.le]
  -- `exp (k ξ) F` increases strictly on `[−h, 0]`, from `F(−h) = 0`
  set k := -(cos θ / sin θ)
  have hd : ∀ x, HasDerivAt (fun x => exp (k * x) * Fm θ t₁ x)
      (exp (k * x) * ((1 + Gm θ t₁ x) / (2 * sin θ))) x := by
    intro x
    have := ((((hasDerivAt_id x).const_mul k).exp).mul (H.hasDerivAt_Fm x))
    refine this.congr_deriv ?_
    simp only [id, mul_one, k]
    field_simp [H.sin_ne]
    ring
  have hmono := strictMonoOn_of_hasDerivAt hd (a := -hh θ t₁) (b := 0) fun x hx => by
    have := H.Gm_ge_half h1 hx.1.le hx.2.le
    have : 0 < 1 + Gm θ t₁ x := by linarith
    have := H.sin_pos
    positivity
  have hξ : -hh θ t₁ < t - θ / 2 := by unfold hh; linarith [ht.1]
  have := hmono ⟨le_rfl, by linarith [H.hh_pos]⟩ ⟨hξ.le, by linarith⟩ hξ
  have e0 : Fm θ t₁ (-hh θ t₁) = 0 := by rw [Fm, H.Am_neg_h, sub_self, zero_div]
  simp only [e0, mul_zero] at this
  exact pos_of_mul_pos_right this (exp_pos _).le

/-! ## The contacts -/

/-- The `β`-wall vanishes at its contact point. -/
theorem bW_c {t : ℝ} (ht : t ∈ Icc 0 (θ - t₁)) :
    bW θ (threePhaseArm θ t₁) t (cx θ t₁ t) (cy θ t₁ t) = 0 := by
  rw [H.bW_eq_c ht.1, min_eq_left ht.2]; ring

/-- The `β`-wall at `t ≥ ψ` passes through the floor vertex `c_β(ψ)`. -/
theorem bW_c_psi {t : ℝ} (ht : θ - t₁ ≤ t) :
    bW θ (threePhaseArm θ t₁) t (cx θ t₁ (θ - t₁)) (cy θ t₁ (θ - t₁)) = 0 := by
  rw [H.bW_eq_c (by linarith [H.psi_pos]), min_eq_right ht]; ring

/-- **Tail contacts** (`0 < t < t₁`). -/
theorem tail_contact {t : ℝ} (ht : t ∈ Ioo 0 t₁) :
    BetaContact θ (threePhaseSofa θ t₁) t (cpt θ t₁ t) !₂[ex θ t₁ t, ey θ t₁ t] := by
  have hψ := H.psi_pos
  have hlt := H.t1_lt
  have htψ : t ≤ θ - t₁ := by linarith [ht.2]
  refine ⟨⟨ht.1, by linarith [ht.2]⟩, mem_c H h1 h1' h2 hW hN hG0 ⟨ht.1.le, htψ⟩, ?_, ?_⟩
  · simp only [inner_nv, PiLp.sub_apply, ex, ey, sin_neg, cos_neg]
    simp
    nlinarith [sin_sq_add_cos_sq t]
  · set f := threePhaseArm θ t₁
    set V := cpt θ t₁ (θ - t₁)
    refine ⟨refl (x0 θ t₁) V, mem_reflect' H h1 h1' h2 hW hN hG0
      (mem_c H h1 h1' h2 hW hN hG0 ⟨hψ.le, le_rfl⟩), subset_closure ⟨mem_e H h1 h1' h2 hW hN hG0
      ⟨ht.1.le, htψ⟩, ?_⟩⟩
    have hWa : aW θ f t (2 * x0 θ t₁ - cx θ t₁ (θ - t₁)) (cy θ t₁ (θ - t₁)) = 0 := by
      have := aW_reflect H.continuous_arm (θ := θ) (θ - t) (cx θ t₁ (θ - t₁)) (cy θ t₁ (θ - t₁))
      rw [sub_sub_cancel] at this
      rw [x0, this]; exact bW_c_psi H h1 h1' h2 hW hN hG0 (by linarith [ht.2])
    have e : refl (x0 θ t₁) V = !₂[2 * x0 θ t₁ - cx θ t₁ (θ - t₁), cy θ t₁ (θ - t₁)] := by
      ext i; fin_cases i <;> simp [V]
    rw [e, inner_sub_al θ f, hWa, aW_eq_Q H.sin_ne]
    have hqx := H.qx_eq (t := t) ht.1.le htψ
    have hqy := H.qy_eq (t := t) ht.1.le htψ
    have hG := H.GG_I_pos h1 hG0 ht.1.le ht.2.le
    have hs := H.sin_pos
    have hsum : cos t * sin (θ - t) + sin t * cos (θ - t) = sin θ := by
      have h := sin_add t (θ - t); rw [add_sub_cancel] at h; linarith
    simp only [qx, qy] at hqx hqy
    rw [hqx, hqy]
    nlinarith [mul_pos (mul_pos hs hs) hG]

/-- **Core contacts** (`t₁ < t < ψ`). -/
theorem core_contact {t : ℝ} (ht : t ∈ Ioo t₁ (θ - t₁)) :
    BetaContact θ (threePhaseSofa θ t₁) t (cpt θ t₁ t) !₂[qx θ t₁ t, qy θ t₁ t] := by
  have hψ := H.psi_pos
  have ht1 := H.t1_pos
  set f := threePhaseArm θ t₁
  have ht0 : t ∈ Icc 0 (θ - t₁) := ⟨by linarith [ht.1], ht.2.le⟩
  refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_c H h1 h1' h2 hW hN hG0 ht0, ?_, ?_⟩
  · rw [inner_sub_be θ f, bW_c H h1 h1' h2 hW hN hG0 ht0, bW_eq_Q]
    simp only [qx, qy]; ring
  · have hθt : θ - t ∈ Icc 0 (θ - t₁) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨refl (x0 θ t₁) (cpt θ t₁ (θ - t)), mem_reflect' H h1 h1' h2 hW hN hG0
      (mem_c H h1 h1' h2 hW hN hG0 hθt), ?_⟩
    have hWa : aW θ f t (2 * x0 θ t₁ - cx θ t₁ (θ - t)) (cy θ t₁ (θ - t)) = 0 := by
      have := aW_reflect H.continuous_arm (θ := θ) (θ - t) (cx θ t₁ (θ - t)) (cy θ t₁ (θ - t))
      rw [sub_sub_cancel] at this
      rw [x0, this]; exact bW_c H h1 h1' h2 hW hN hG0 hθt
    have e : refl (x0 θ t₁) (cpt θ t₁ (θ - t)) =
        !₂[2 * x0 θ t₁ - cx θ t₁ (θ - t), cy θ t₁ (θ - t)] := by
      ext i; fin_cases i <;> simp
    rw [e]
    -- `g(s) = A_{q(s)}(t)`, with `g(t) = 0` and `g'(t) = −s F(t) < 0`
    set g : ℝ → ℝ := fun s => aW θ f t (qx θ t₁ s) (qy θ t₁ s) + 1 with hg
    have hg0 : g t = 0 := by
      simp only [hg]; rw [aW_eq_Q H.sin_ne]; simp only [qx, qy]; ring
    have hgd : HasDerivAt g (-(FF θ t₁ t * sin θ)) t := by
      have h := ((((H.hasDerivAt_qx t).sub_const (Y0 θ f t)).mul_const (sin (θ - t))).add
        (((H.hasDerivAt_qy t).sub_const (Y1 θ f t)).mul_const (cos (θ - t)))).add_const 1
      refine h.congr_deriv ?_
      have hsum : cos t * sin (θ - t) + sin t * cos (θ - t) = sin θ := by
        have h := sin_add t (θ - t); rw [add_sub_cancel] at h; linarith
      linear_combination (-FF θ t₁ t) * hsum
    have hev := eventually_neg_right hgd hg0
      (by have := FF_pos_core H h1 h1' h2 hW hN hG0 ht; have := H.sin_pos; nlinarith)
    have hq : Continuous fun s => (!₂[qx θ t₁ s, qy θ t₁ s] : ℝ²) :=
      continuous_vec2 H.continuous_qx H.continuous_qy
    have hlim : Tendsto (fun s => (!₂[qx θ t₁ s, qy θ t₁ s] : ℝ²)) (𝓝[>] t)
        (𝓝 !₂[qx θ t₁ t, qy θ t₁ t]) := (hq.tendsto t).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hev, Ioo_mem_nhdsGT ht.2] with s hs hsI
    refine ⟨mem_q H h1 h1' h2 hW hN hG0 ⟨by linarith [ht.1, hsI.1], hsI.2.le⟩, ?_⟩
    rw [inner_sub_al θ f, hWa]
    simp only [hg] at hs
    linarith

/-! ## The leftmost point and the cover -/

theorem cx_ge_half {r : ℝ} (hr : r ∈ Icc 0 (θ - t₁)) : cx θ t₁ (π / 2) ≤ cx θ t₁ r := by
  have hψ := H.psi_gt h1
  rcases le_total r (π / 2) with h | h
  · refine antitoneOn_of_hasDerivAt H.hasDerivAt_cx (a := 0) (b := π / 2) (fun x hx => ?_)
      ⟨hr.1, h⟩ ⟨by linarith [pi_pos], le_rfl⟩ h
    have := H.rho_ge_half h1 h1' h2 (r := x) (by linarith [hx.2])
    have := cos_nonneg_of hx.1.le hx.2.le
    nlinarith
  · refine monotoneOn_of_hasDerivAt H.hasDerivAt_cx (a := π / 2) (b := θ - t₁) (fun x hx => ?_)
      ⟨le_rfl, hψ.le⟩ ⟨h, hr.2⟩ h
    have := H.rho_ge_half h1 h1' h2 (r := x) hx.2.le
    have := cos_nonpos_of hx.1.le (by linarith [hx.2, H.psi_lt_pi])
    nlinarith

theorem left_bound {p : ℝ²} (hp : p ∈ threePhaseSofa θ t₁) : cx θ t₁ (π / 2) ≤ p 0 := by
  rw [eq_vec2 p, H.mem_iff_of_swept h1 h1' h2 hN] at hp
  obtain ⟨hy, ⟨hl, -⟩, -⟩ := hp
  obtain ⟨r, hr, -, e⟩ := H.Lc_spec h1 h1' h2 hy
  rw [e] at hl
  exact (cx_ge_half H h1 h1' h2 hW hN hG0 hr).trans hl

theorem cover {y : ℝ} (hy : y ∈ Ioc (cx θ t₁ (π / 2)) (x0 θ t₁)) :
    ∃ t P Q, BetaContact θ (threePhaseSofa θ t₁) t P Q ∧ min (P 0) (Q 0) < y ∧
      y < max (P 0) (Q 0) := by
  have hψ := H.psi_gt h1
  have hlt := H.t1_lt
  have hθ := H.θ_pos
  have hθπ := H.lt
  have hc2 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  -- `q₁ > x₀` just before `θ/2`
  have hF := H.FF_right_pos h1 (t := θ / 2) le_rfl (by linarith)
  have hGF : GG θ t₁ (θ / 2) = FF θ t₁ (θ / 2) := by rw [GG]; ring_nf
  have hqd : HasDerivAt (fun s => qx θ t₁ s - x0 θ t₁)
      (-(GG θ t₁ (θ / 2) * cos (θ - θ / 2) + FF θ t₁ (θ / 2) * cos (θ / 2))) (θ / 2) :=
    (H.hasDerivAt_qx (θ / 2)).sub_const _
  have hev := eventually_pos_left hqd (by simp [H.qx_half]) (by
    rw [hGF, show θ - θ / 2 = θ / 2 by ring]; nlinarith [mul_pos hF hc2])
  obtain ⟨t₂, ht₂, ht₂I⟩ := (hev.and (Ioo_mem_nhdsLT hlt)).exists
  have hlr : ∀ t ∈ Icc t₂ (π / 2), cx θ t₁ t < qx θ t₁ t := by
    intro t ht
    have h0 : 0 < t := by linarith [ht.1, ht₂I.1, H.t1_pos]
    have hq := H.qx_eq (t := t) h0.le (by linarith [ht.2])
    have hG := (H.GG_core h1 h1' h2 (t := t) (by linarith [ht.1, ht₂I.1])
      (by linarith [ht.2])).1
    have hs := sin_pos_of_pos_of_lt_pi h0 (by linarith [ht.2, pi_pos])
    have hc := cos_nonneg_of h0.le ht.2
    rw [hq, ex]
    nlinarith [mul_nonneg (mul_nonneg H.sin_pos.le hG) hc]
  obtain ⟨t, ht, hl, hr⟩ := exists_between_of_cont H.continuous_cx H.continuous_qx
    (by linarith [ht₂I.2]) hlr (y := y) (by linarith [hy.2]) hy.1
  have htI : t ∈ Ioo t₁ (θ - t₁) := ⟨by linarith [ht.1, ht₂I.1], by linarith [ht.2]⟩
  refine ⟨t, _, _, core_contact H h1 h1' h2 hW hN hG0 htI, ?_, ?_⟩
  · simp; exact Or.inl hl
  · simp; exact Or.inr hr

/-- **The `β`-contact family of the three-phase sofa.** -/
theorem betaFamily :
    BetaFamily θ (threePhaseSofa θ t₁) (x0 θ t₁) (cx θ t₁ (π / 2)) (θ - t₁) t₁ (cpt θ t₁) where
  θ_lt := H.lt
  compact := (sofaOfArm_mem_classI H.θ_pos H.lt _).1
  subset := (sofaOfArm_mem_classI H.θ_pos H.lt _).2.1
  symm := fun p hp => mem_reflect' H h1 h1' h2 hW hN hG0 hp
  ψ_pos := H.psi_pos
  ψ_le := by linarith [H.t1_pos]
  t₁_mem := ⟨H.t1_pos, by linarith [H.t1_lt]⟩
  cont := (continuous_vec2 H.continuous_cx H.continuous_cy).continuousOn
  mem := fun t ht => mem_c H h1 h1' h2 hW hN hG0 ht
  floor := by simp [H.cy_psi]
  contact := fun t ht htm => by
    rcases lt_or_gt_of_ne htm with h | h
    · exact ⟨_, tail_contact H h1 h1' h2 hW hN hG0 ⟨ht.1, h⟩⟩
    · exact ⟨_, core_contact H h1 h1' h2 hW hN hG0 ⟨h, ht.2⟩⟩
  left := fun p hp => left_bound H h1 h1' h2 hW hN hG0 hp
  cover := fun y hy => cover H h1 h1' h2 hW hN hG0 hy

end Three

/-- **The contacts of `G_θ` on `[θ₂, θc]`** (proof of Lemma 20.9.3 for the three-phase sofa). -/
theorem gContacts_three {θ : ℝ} (h2 : θ₂ ≤ θ) (hc : θ ≤ θc) : GContacts θ := by
  have hθc := (Theta3.θc_lt_β' ThreePhaseMatch.g3StrictAnti).le
  have hβ : θ ≤ Theta3.β := hc.trans hθc
  have hθ := mem_range_of_le h2 hβ
  obtain ⟨hgt, hlt, h56⟩ := mem_threePhaseRange_bounds hθ
  have hs := ThreePhaseMatch.threePhaseAngle_spec hgt hlt
  have H : Hyp θ (threePhaseAngle θ) := ⟨hgt, hlt, hs⟩
  obtain ⟨h1, h1'⟩ := T1_on hθc θ _ h2 hc hs
  have hT2 := T2_on hθc θ _ h2 hc hs
  have hW := H.one_sub_sin_psi_le h1 h1' hT2 (by linarith [cos_lt_of_θ₂_le h2 hlt]) h56
  have hN := sweptNiche_on' θ _ h2 hc hs
  have hG0 := Theta3.G0_pos_of_θc_le hθc θ ⟨h2, hc⟩
  rw [← H.GG_zero] at hG0
  unfold GContacts
  rw [Gobtuse_of_le h2]
  exact (Three.betaFamily H h1 h1' hT2 hW hN hG0).contactData

end AngledSofa.Obtuse.PatternI.R2093
