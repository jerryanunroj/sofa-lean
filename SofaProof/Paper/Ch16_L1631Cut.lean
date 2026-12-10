import SofaProof.Paper.Ch16_L1631Loss
import SofaProof.Paper.Ch16_L1631Impl

/-!
# Lemma 16.3.1 (Crossing of the arm gap), second statement: the moving Gerver cut

**Lemma 16.3.1.** At every zero of `Δ∗` its derivative with respect to `k` is positive. The same
holds for `𝒟` along the moving cut at fixed `L` whenever `M ≤ L ≤ H_max`.

This file proves the second statement. Fix `0 < L ≤ H_max = θ₂/2`. For an angle
`θ ∈ [π/2, θ₂]` (`a = −cos θ`, `s = sin θ`, `k = a/s ≥ 0`) the Gerver cut is the solution
`d ∈ [0, L]` of `d + 2Φ(θ, L, d) = θ − L` (Section 16.3.2, "The moving cut"), where `Φ` is the
phase angle of (16.4) at prescribed lengths (`PhT`); `cutRes L (θ, d)` is the residual. By
Lemma 16.2.2 the left side increases strictly in `d`, so the cut is unique (`gcut_unique`). It
exists exactly on the Gerver range `GRange L`; this is the paper's range `M ≤ L` ("At `d = L` it
is at least `θ − L` by the definition of `M`. Strict increase gives a unique cut, with `d = L`
only at `M`. For `L < M` the same test excludes a cut"). The gap is `𝒟 = V − X(d)` (`gapQ`),
with `V = VSol`, `X = Xs` the moment solution at prescribed lengths (`Ch16L1622Sol.lean`).

* `lemma_16_3_1_cut`: at every angle of the Gerver range where `𝒟` vanishes along the cut,
  `θ ↦ 𝒟(θ, d(θ))` has a positive derivative within the Gerver range. If the cut is inside
  (`d < L`), the Gerver range is a neighborhood of the angle within `[π/2, θ₂]`, so this is the
  derivative along `[π/2, θ₂]` (a two-sided derivative at interior angles); at `d = L`
  (`L = M`) it is the one-sided derivative from the Gerver range, as in the paper. In all cases
  the theorem also identifies the derivative with the chain-rule value
  `𝒟_θ + 𝒟_d (1 − 2Φ_θ)/(1 + 2Φ_d)` built from the two-sided partial derivatives at the cut
  (the formulas extend smoothly past `d = L`), and this value is positive.
* `lemma_16_3_1_cut_k`: the same in the paper's variable `k`, `θ = π/2 + arctan k`.

The proof is the printed one, in `θ`-units (`∂_k = s² ∂_θ`):

* the cut moves with `d' = ℓ/(1 + 2Φ_d)`, `ℓ = 1 − 2Φ_θ` (`implicit_hasDerivWithinAt`; the
  joint differentiability of `Φ` and `𝒟` in `(θ, d)` comes from `Ch16_L1621GSmooth.lean`);
* the chain rule `d𝒟/dθ = 𝒟_θ + 𝒟_d d'`;
* the gain `𝒟_θ > rE max(0, ℓ)` (`gain_theta`, `Ch16_L1631Gain.lean`) and the loss
  `0 < −𝒟_d ≤ rE(1 + 2Φ_d)` (`loss_theta`, `Ch16_L1631Loss.lean`), (16.21);
* `L > 2/3` and `d > 0` on the cut (`two_thirds_lt_of_cut`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AngledSofa.Paper.L1631G

open Real Set Filter Topology AngledSofa.FiveSofa AngledSofa.FiveSofa.L1621
  AngledSofa.FiveSofa.Moments AngledSofa.Paper.L1622 AngledSofa.Paper.L1621G

variable {L : ℝ}

/-- The residual of the Gerver cut equation `d + 2Φ(θ, L, d) = θ − L`, at `q = (θ, d)`. -/
def cutRes (L : ℝ) (q : ℝ × ℝ) : ℝ := q.2 + 2 * PhT L q.2 q.1 + L - q.1

/-- The arm gap `𝒟 = V − X(d)` at prescribed lengths `(L, d)`, at `q = (θ, d)`. -/
def gapQ (L : ℝ) (q : ℝ × ℝ) : ℝ :=
  VSol (-cos q.1) (sin q.1) L q.2 - Xs (-cos q.1) (sin q.1) L q.2 q.2

/-- The Gerver range at fixed `L`: the angles of `[π/2, θ₂]` at which the Gerver cut exists. -/
def GRange (L : ℝ) : Set ℝ :=
  {θ | θ ∈ Icc (π / 2) θ₂ ∧ ∃ d ∈ Icc 0 L, cutRes L (θ, d) = 0}

open Classical in
/-- The Gerver cut `d(θ)` (unique by `gcut_unique`); it is only used on the Gerver range. -/
def gcut (L θ : ℝ) : ℝ :=
  if h : ∃ d ∈ Icc 0 L, cutRes L (θ, d) = 0 then h.choose else L

theorem gcut_spec {θ : ℝ} (hθ : θ ∈ GRange L) :
    gcut L θ ∈ Icc 0 L ∧ cutRes L (θ, gcut L θ) = 0 := by
  have h := hθ.2
  simp only [gcut, dif_pos h]
  exact h.choose_spec

/-! ## Joint differentiability -/

section Joint

variable (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
include hL0 hL

theorem diff_uQ {q : ℝ × ℝ} (hq : q ∈ UL L) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => uSol (-cos q.1) (sin q.1) L q.2) q :=
  ((cd_uSol hL0 (L_le_pi_of hL0 hL)).contDiffAt
    ((isOpen_UL hL0 (L_le_pi_of hL0 hL)).mem_nhds hq)).differentiableAt (by norm_num)

theorem diff_vQ {q : ℝ × ℝ} (hq : q ∈ UL L) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => vSol (-cos q.1) (sin q.1) L q.2) q :=
  ((cd_vSol hL0 (L_le_pi_of hL0 hL)).contDiffAt
    ((isOpen_UL hL0 (L_le_pi_of hL0 hL)).mem_nhds hq)).differentiableAt (by norm_num)

theorem diff_VQ {q : ℝ × ℝ} (hq : q ∈ UL L) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => VSol (-cos q.1) (sin q.1) L q.2) q :=
  ((cd_VSol hL0 (L_le_pi_of hL0 hL)).contDiffAt
    ((isOpen_UL hL0 (L_le_pi_of hL0 hL)).mem_nhds hq)).differentiableAt (by norm_num)

theorem diff_XQ {q : ℝ × ℝ} (hq : q ∈ UL L) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => Xs (-cos q.1) (sin q.1) L q.2 q.2) q := by
  have hX : DifferentiableAt ℝ (fun w : (ℝ × ℝ) × ℝ => Xs (-cos w.1.1) (sin w.1.1) L w.1.2 w.2)
      (q, q.2) :=
    ((cd_Xs hL0 (L_le_pi_of hL0 hL)).contDiffAt
      ((isOpen_UL1 hL0 (L_le_pi_of hL0 hL)).mem_nhds ⟨hq, trivial⟩)).differentiableAt
      (by norm_num)
  have hm : DifferentiableAt ℝ (fun q : ℝ × ℝ => ((q, q.2) : (ℝ × ℝ) × ℝ)) q :=
    differentiableAt_id.prodMk differentiableAt_snd
  exact hX.comp q hm

theorem diff_gap {θ d : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hd : d ∈ Icc 0 L) :
    DifferentiableAt ℝ (gapQ L) (θ, d) := by
  have hq := mem_Ud hθ hL0 hL hd
  exact (diff_VQ hL0 hL hq).sub (diff_XQ hL0 hL hq)

theorem diff_cut {θ d : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hd : d ∈ Icc 0 L) :
    DifferentiableAt ℝ (cutRes L) (θ, d) := by
  have hq : ((θ, d) : ℝ × ℝ) ∈ UL L := mem_Ud hθ hL0 hL hd
  have hu := diff_uQ hL0 hL hq
  have hv := diff_vQ hL0 hL hq
  have hA : DifferentiableAt ℝ (fun q : ℝ × ℝ => AT L q.2 q.1) (θ, d) := by
    have e : (fun q : ℝ × ℝ => AT L q.2 q.1) = fun q : ℝ × ℝ =>
        1 / 2 + -cos q.1 + sin q.1 * (sin q.1 * uSol (-cos q.1) (sin q.1) L q.2) := rfl
    rw [e]; fun_prop
  have hB : DifferentiableAt ℝ (fun q : ℝ × ℝ => BT L q.2 q.1) (θ, d) := by
    have e : (fun q : ℝ × ℝ => BT L q.2 q.1) = fun q : ℝ × ℝ =>
        sin q.1 * (1 + vSol (-cos q.1) (sin q.1) L q.2) -
          -cos q.1 * (sin q.1 * uSol (-cos q.1) (sin q.1) L q.2) := rfl
    rw [e]; fun_prop
  obtain ⟨-, -, -, -, -, -, hA1, hB2, -⟩ := phase_static hθ hL0 hL hd
  have hs := (prm_of hθ hL0 hL).s_pos
  have hP := differentiableAt_phiOf₂ hA hB hA1.le (by simp only; linarith)
  have e : cutRes L = fun q : ℝ × ℝ => q.2 + 2 * phiOf (AT L q.2 q.1) (BT L q.2 q.1) + L - q.1 :=
    rfl
  rw [e]
  exact ((differentiableAt_snd.add (hP.const_mul 2)).add_const L).sub differentiableAt_fst

/-- **The partial derivatives at a cut** `(θ, d)`: `∂_θ (cutRes) = 2Φ_θ − 1`,
`∂_d (cutRes) = 1 + 2Φ_d` with `|Φ_d| < 1/2` (Lemma 16.2.2), `∂_θ 𝒟 = V_θ − ∂_θ X(d)` and
`∂_d 𝒟 = DdA`. -/
theorem partials {θ d : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hd : d ∈ Icc 0 L) :
    fderiv ℝ (cutRes L) (θ, d) (1, 0) = 2 * deriv (PhT L d) θ - 1 ∧
      (∃ Φ' : ℝ, HasDerivAt (fun d' => PhT L d' θ) Φ' d ∧
        fderiv ℝ (cutRes L) (θ, d) (0, 1) = 1 + 2 * Φ' ∧ |Φ'| < 1 / 2) ∧
      fderiv ℝ (gapQ L) (θ, d) (1, 0) = dYA2 L d θ L - dXA L d θ d ∧
      fderiv ℝ (gapQ L) (θ, d) (0, 1) = DdA L d θ := by
  have hLπ := L_le_pi_of hL0 hL
  have hU := mem_Ud hθ hL0 hL hd
  have hΛ := (diff_cut hL0 hL hθ hd).hasFDerivAt
  have hG := (diff_gap hL0 hL hθ hd).hasFDerivAt
  have line1 : HasDerivAt (fun t => ((t, d) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) θ :=
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ d)
  have line2 : HasDerivAt (fun t => ((θ, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) d :=
    (hasDerivAt_const d θ).prodMk (hasDerivAt_id d)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := hΛ.comp_hasDerivAt θ line1
    have hP := (phase_theta hθ hL0 hL hd).1
    have h2 : HasDerivAt (fun t => cutRes L (t, d)) (2 * deriv (PhT L d) θ - 1) θ :=
      ((((hasDerivAt_const θ d).add (hP.const_mul 2)).add_const L).sub
        (hasDerivAt_id θ)).congr_deriv (by ring)
    exact h1.unique h2
  · have h1 := hΛ.comp_hasDerivAt d line2
    set Λd := fderiv ℝ (cutRes L) (θ, d) (0, 1)
    have h2 : HasDerivAt (fun t => PhT L t θ) ((Λd - 1) / 2) d := by
      have h3 := (((h1.sub (hasDerivAt_id d)).sub_const L).add_const θ).div_const 2
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [Pi.sub_apply, Function.comp_apply, cutRes, id_eq]
      ring
    have h := prm_of hθ hL0 hL
    have hΦ : ∀ d' ∈ Icc 0 L, PhT L d' θ ∈ Ico 0 (π / 2) ∧
        Aph (-cos θ) (sin θ) L d' * cos (PhT L d' θ) -
          Bph (-cos θ) (sin θ) L d' * sin (PhT L d' θ) = 1 / 2 := fun d' hd' =>
      phiOf_spec (h.Aph_gt hd').le (by
        have h1 := h.Bph_ge hd'
        have h2 : 0 < Bph (-cos θ) (sin θ) L d' := by linarith [h.s_pos]
        exact h2)
    obtain ⟨Φ', hΦ', -, -, hb⟩ := h.core (Φ := fun d' => PhT L d' θ) hΦ hd
    have heq := (uniqueDiffOn_Icc hL0 d hd).eq_deriv _ h2.hasDerivWithinAt hΦ'
    refine ⟨Φ', heq ▸ h2, by linarith, hb⟩
  · have h1 := hG.comp_hasDerivAt θ line1
    have h2 : HasDerivAt (fun t => gapQ L (t, d)) (dYA2 L d θ L - dXA L d θ d) θ :=
      (var_data hθ hL0 hL hd).2.2.1.sub (hasDerivAt_dXA hL0 hLπ hU d)
    exact h1.unique h2
  · have h1 := hG.comp_hasDerivAt d line2
    exact h1.unique (hasDerivAt_gap_d hθ hL0 hL hd)

/-! ## The Gerver cut -/

/-- The left side of the cut equation increases strictly in `d` (Lemma 16.2.2). -/
theorem cutRes_strictMono {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) :
    StrictMonoOn (fun d => cutRes L (θ, d)) (Icc 0 L) := by
  have h := prm_of hθ hL0 hL
  have hΦ : ∀ d' ∈ Icc 0 L, PhT L d' θ ∈ Ico 0 (π / 2) ∧
      Aph (-cos θ) (sin θ) L d' * cos (PhT L d' θ) -
        Bph (-cos θ) (sin θ) L d' * sin (PhT L d' θ) = 1 / 2 := fun d' hd' =>
    phiOf_spec (h.Aph_gt hd').le (by
      have h1 := h.Bph_ge hd'
      have h2 : 0 < Bph (-cos θ) (sin θ) L d' := by linarith [h.s_pos]
      exact h2)
  have hm := (lemma_16_2_2 hθ hL0 hL (Φ := fun d' => PhT L d' θ) hΦ).2.1
  intro x hx y hy hxy
  have := hm hx hy hxy
  simp only [cutRes]
  linarith

/-- **The Gerver cut is unique** (Section 16.3.2). -/
theorem gcut_unique {θ d : ℝ} (hθ : θ ∈ GRange L) (hd : d ∈ Icc 0 L)
    (h0 : cutRes L (θ, d) = 0) : gcut L θ = d := by
  obtain ⟨hg, hg0⟩ := gcut_spec hθ
  exact (cutRes_strictMono hL0 hL hθ.1).injOn hg hd (hg0.trans h0.symm)

theorem continuousAt_cutRes_fst {θ d : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hd : d ∈ Icc 0 L) :
    ContinuousAt (fun t => cutRes L (t, d)) θ :=
  (diff_cut hL0 hL hθ hd).continuousAt.comp (f := fun t => ((t, d) : ℝ × ℝ))
    (continuousAt_id.prodMk continuousAt_const)

theorem continuousOn_cutRes_snd {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) :
    ContinuousOn (fun d => cutRes L (θ, d)) (Icc 0 L) := fun d hd =>
  ((diff_cut hL0 hL hθ hd).continuousAt.comp (f := fun t => ((θ, t) : ℝ × ℝ))
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

/-- **The Gerver cut moves continuously** within the Gerver range. -/
theorem gcut_continuousWithinAt {θ₀ : ℝ} (hθ₀ : θ₀ ∈ GRange L) :
    ContinuousWithinAt (gcut L) (GRange L) θ₀ := by
  obtain ⟨hd₀, hz₀⟩ := gcut_spec hθ₀
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro b hb
    rcases lt_or_ge b 0 with hb0 | hb0
    · exact eventually_nhdsWithin_of_forall fun θ hθ => lt_of_lt_of_le hb0 (gcut_spec hθ).1.1
    · have hbI : b ∈ Icc 0 L := ⟨hb0, hb.le.trans hd₀.2⟩
      have hneg : cutRes L (θ₀, b) < 0 := by
        have := cutRes_strictMono hL0 hL hθ₀.1 hbI hd₀ hb
        simp only at this
        rwa [hz₀] at this
      have hev := (continuousAt_cutRes_fst hL0 hL hθ₀.1 hbI).eventually (gt_mem_nhds hneg)
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with θ h1 hθ
      obtain ⟨hdI, hz⟩ := gcut_spec hθ
      by_contra hc
      push Not at hc
      have := (cutRes_strictMono hL0 hL hθ.1).monotoneOn hdI hbI hc
      linarith
  · intro b hb
    rcases lt_or_ge L b with hbL | hbL
    · exact eventually_nhdsWithin_of_forall fun θ hθ => lt_of_le_of_lt (gcut_spec hθ).1.2 hbL
    · have hbI : b ∈ Icc 0 L := ⟨hd₀.1.trans hb.le, hbL⟩
      have hpos : 0 < cutRes L (θ₀, b) := by
        have := cutRes_strictMono hL0 hL hθ₀.1 hd₀ hbI hb
        simp only at this
        rwa [hz₀] at this
      have hev := (continuousAt_cutRes_fst hL0 hL hθ₀.1 hbI).eventually (lt_mem_nhds hpos)
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with θ h1 hθ
      obtain ⟨hdI, hz⟩ := gcut_spec hθ
      by_contra hc
      push Not at hc
      have := (cutRes_strictMono hL0 hL hθ.1).monotoneOn hbI hdI hc
      linarith

/-- On the cut, `L > 2/3` and `d > 0`. -/
theorem cut_facts {θ : ℝ} (hθ : θ ∈ GRange L) : 2 / 3 < L ∧ 0 < gcut L θ := by
  obtain ⟨hd, hz⟩ := gcut_spec hθ
  have hcut : gcut L θ + 2 * PhT L (gcut L θ) θ = θ - L := by
    simp only [cutRes] at hz; linarith
  exact two_thirds_lt_of_cut hθ.1 hL0 hL hd hcut

/-- **An inner cut persists**: if the cut at `θ₀` is inside (`d < L`), the Gerver range is a
neighborhood of `θ₀` within `[π/2, θ₂]`. -/
theorem GRange_mem_nhdsWithin {θ₀ : ℝ} (hθ₀ : θ₀ ∈ GRange L) (hlt : gcut L θ₀ < L) :
    GRange L ∈ 𝓝[Icc (π / 2) θ₂] θ₀ := by
  obtain ⟨hd₀, hz₀⟩ := gcut_spec hθ₀
  have hpos := (cut_facts hL0 hL hθ₀).2
  have h0I : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL0.le⟩
  have hLI : L ∈ Icc 0 L := ⟨hL0.le, le_rfl⟩
  have hneg : cutRes L (θ₀, 0) < 0 := by
    have := cutRes_strictMono hL0 hL hθ₀.1 h0I hd₀ hpos
    simp only at this; rwa [hz₀] at this
  have hposL : 0 < cutRes L (θ₀, L) := by
    have := cutRes_strictMono hL0 hL hθ₀.1 hd₀ hLI hlt
    simp only at this; rwa [hz₀] at this
  have e1 := (continuousAt_cutRes_fst hL0 hL hθ₀.1 h0I).eventually (gt_mem_nhds hneg)
  have e2 := (continuousAt_cutRes_fst hL0 hL hθ₀.1 hLI).eventually (lt_mem_nhds hposL)
  have : ∀ᶠ θ in 𝓝[Icc (π / 2) θ₂] θ₀, θ ∈ GRange L := by
    filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, self_mem_nhdsWithin]
      with θ h1 h2 hθ
    refine ⟨hθ, ?_⟩
    have hivt := intermediate_value_Icc hL0.le (continuousOn_cutRes_snd hL0 hL hθ)
    obtain ⟨d, hd, hd0⟩ := hivt ⟨h1.le, h2.le⟩
    exact ⟨d, hd, hd0⟩
  exact this

end Joint

/-! ## Lemma 16.3.1 along the moving cut -/

/-- **Lemma 16.3.1 (Crossing of the arm gap), second statement, in `θ`.** Fix
`0 < L ≤ H_max = θ₂/2`. Let `θ₀` be an angle of the Gerver range (the cut
`d + 2Φ(θ, L, d) = θ − L`, `0 ≤ d ≤ L`, exists at `θ₀`; this is the range `M ≤ L`) at which
the gap `𝒟 = V − X(d)` vanishes on the cut `d₀ = d(θ₀)`. Then `θ ↦ 𝒟(θ, d(θ))` along the moving
cut has a positive derivative `D'` at `θ₀`, within the Gerver range. Moreover `D'` is the
chain-rule value `𝒟_θ + 𝒟_d · d'` with `d' = (1 − 2Φ_θ)/(1 + 2Φ_d)`, where `𝒟_θ`, `𝒟_d`, `Φ_θ`,
`Φ_d` are the (two-sided) partial derivatives at `(θ₀, d₀)` and `1 + 2Φ_d > 0`; and if the cut is
inside (`d₀ < L`), the Gerver range is a neighborhood of `θ₀` within `[π/2, θ₂]`. -/
theorem lemma_16_3_1_cut (hL0 : 0 < L) (hL : L ≤ θ₂ / 2) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ GRange L)
    (hz : gapQ L (θ₀, gcut L θ₀) = 0) :
    ∃ D' : ℝ, 0 < D' ∧ HasDerivWithinAt (fun θ => gapQ L (θ, gcut L θ)) D' (GRange L) θ₀ ∧
      (∃ Dθ Dd Φθ Φd : ℝ, HasDerivAt (fun θ => gapQ L (θ, gcut L θ₀)) Dθ θ₀ ∧
        HasDerivAt (fun d => gapQ L (θ₀, d)) Dd (gcut L θ₀) ∧
        HasDerivAt (PhT L (gcut L θ₀)) Φθ θ₀ ∧
        HasDerivAt (fun d => PhT L d θ₀) Φd (gcut L θ₀) ∧
        0 < 1 + 2 * Φd ∧ D' = Dθ + Dd * ((1 - 2 * Φθ) / (1 + 2 * Φd))) ∧
      (gcut L θ₀ < L → GRange L ∈ 𝓝[Icc (π / 2) θ₂] θ₀) := by
  obtain ⟨hd₀, hc₀⟩ := gcut_spec hθ₀
  set d₀ := gcut L θ₀ with hd₀def
  have hθ := hθ₀.1
  obtain ⟨hΛθ, ⟨Φ', hΦ', hΛd, hb⟩, hDθ, hDd⟩ := partials hL0 hL hθ hd₀
  have hΛ := (diff_cut hL0 hL hθ hd₀).hasFDerivAt
  have hG := (diff_gap hL0 hL hθ hd₀).hasFDerivAt
  have hP : 0 < 1 + 2 * Φ' := by linarith [(abs_lt.mp hb).1]
  have hβ : fderiv ℝ (cutRes L) (θ₀, d₀) (0, 1) ≠ 0 := by rw [hΛd]; exact hP.ne'
  have hc := implicit_hasDerivWithinAt hΛ hβ (gcut_continuousWithinAt hL0 hL hθ₀)
    (fun θ hθ => (gcut_spec hθ).2) hc₀
  set c' := -fderiv ℝ (cutRes L) (θ₀, d₀) (1, 0) / fderiv ℝ (cutRes L) (θ₀, d₀) (0, 1)
    with hc'
  have hcurve : HasDerivWithinAt (fun θ => ((θ, gcut L θ) : ℝ × ℝ)) ((1 : ℝ), c')
      (GRange L) θ₀ := (hasDerivWithinAt_id θ₀ _).prodMk hc
  have hcomp := hG.comp_hasDerivWithinAt θ₀ hcurve
  -- the partial derivatives
  have line1 : HasDerivAt (fun t => ((t, d₀) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) θ₀ :=
    (hasDerivAt_id θ₀).prodMk (hasDerivAt_const θ₀ d₀)
  have line2 : HasDerivAt (fun t => ((θ₀, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) d₀ :=
    (hasDerivAt_const d₀ θ₀).prodMk (hasDerivAt_id d₀)
  have hpθ := hG.comp_hasDerivAt θ₀ line1
  have hpd := hG.comp_hasDerivAt d₀ line2
  rw [hDθ] at hpθ
  rw [hDd] at hpd
  have hΦθ := (phase_theta hθ hL0 hL hd₀).1
  -- the value of the derivative: `𝒟_θ + 𝒟_d d'`
  have hlin : fderiv ℝ (gapQ L) (θ₀, d₀) ((1 : ℝ), c') =
      fderiv ℝ (gapQ L) (θ₀, d₀) (1, 0) + c' * fderiv ℝ (gapQ L) (θ₀, d₀) (0, 1) := by
    have : ((1 : ℝ), c') = ((1 : ℝ), (0 : ℝ)) + c' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  set ℓ := 1 - 2 * deriv (PhT L d₀) θ₀ with hℓ
  have hc'v : c' = ℓ / (1 + 2 * Φ') := by rw [hc', hΛθ, hΛd, hℓ]; ring
  set Dθ := dYA2 L d₀ θ₀ L - dXA L d₀ θ₀ d₀ with hDθdef
  set Dd := DdA L d₀ θ₀ with hDddef
  have hval : fderiv ℝ (gapQ L) (θ₀, d₀) ((1 : ℝ), c') = Dθ + Dd * (ℓ / (1 + 2 * Φ')) := by
    rw [hlin, hDθ, hDd, hc'v]; ring
  refine ⟨_, ?_, hcomp, ⟨Dθ, Dd, deriv (PhT L d₀) θ₀, Φ', hpθ, hpd, hΦθ, hΦ', hP, hval⟩,
    GRange_mem_nhdsWithin hL0 hL hθ₀⟩
  rw [hval]
  -- the gain and the loss
  have hcut : d₀ + 2 * PhT L d₀ θ₀ = θ₀ - L := by simp only [cutRes] at hc₀; linarith
  obtain ⟨hLlen, -⟩ := two_thirds_lt_of_cut hθ hL0 hL hd₀ hcut
  have hmatch : VT L d₀ θ₀ = XA L d₀ θ₀ d₀ := sub_eq_zero.mp hz
  obtain ⟨-, hgain⟩ := gain_theta hθ hL0 hL hd₀ hLlen hmatch
  have hX1 : XA L d₀ θ₀ d₀ ≤ 1 := by
    have h := prm_of hθ hL0 hL
    have hM := h.setup hd₀
    have hw : pw d₀ (YA1 L d₀ θ₀) (YA2 L d₀ θ₀) L = VT L d₀ θ₀ := by
      have hj : YA1 L d₀ θ₀ d₀ = YA2 L d₀ θ₀ d₀ := hM.junction
      rw [pw_ge' hj hd₀.2]
      exact (sol_moments h.s_ne (h.Mden_pos hd₀).ne' h.Sk_ne).2.2
    have := hM.V_lt_one
    rw [← hmatch]
    have h' : pw d₀ (YA1 L d₀ θ₀) (YA2 L d₀ θ₀) L < 1 := this
    rw [hw] at h'; exact h'.le
  obtain ⟨hloss0, hloss⟩ := loss_theta hθ hL0 hL hd₀ hX1
  have hl := hloss Φ' hΦ'.hasDerivWithinAt
  have hs := (prm_of hθ hL0 hL).s_pos
  set r := EA L d₀ θ₀ / sin θ₀ with hr
  have hr0 : 0 < r := div_pos (exp_pos _) hs
  rcases le_or_gt ℓ 0 with hm | hm
  · rw [max_eq_left hm, mul_zero] at hgain
    have : 0 ≤ Dd * (ℓ / (1 + 2 * Φ')) := by
      apply mul_nonneg_of_nonpos_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg hm hP.le)
      linarith
    linarith
  · rw [max_eq_right hm.le] at hgain
    have k : -(r * ℓ) ≤ Dd * (ℓ / (1 + 2 * Φ')) := by
      have e : Dd * (ℓ / (1 + 2 * Φ')) = ℓ * Dd / (1 + 2 * Φ') := by ring
      rw [e, le_div_iff₀ hP]
      have := mul_le_mul_of_nonneg_left (show 0 ≤ Dd + r * (1 + 2 * Φ') by linarith) hm.le
      nlinarith
    linarith

/-- **Lemma 16.3.1, second statement, in the paper's variable `k`.** With
`θ(k) = π/2 + arctan k` (so `k = −cot θ = a/s`) and `0 < L ≤ H_max`, at every `k` whose angle
lies in the Gerver range and at which the gap vanishes on the cut, `k ↦ 𝒟(θ(k), d(θ(k)))` has a
positive derivative within the Gerver range (in `k`). -/
theorem lemma_16_3_1_cut_k (hL0 : 0 < L) (hL : L ≤ θ₂ / 2) {k : ℝ}
    (hk : π / 2 + arctan k ∈ GRange L)
    (hz : gapQ L (π / 2 + arctan k, gcut L (π / 2 + arctan k)) = 0) :
    ∃ D' : ℝ, 0 < D' ∧ HasDerivWithinAt
      (fun k => gapQ L (π / 2 + arctan k, gcut L (π / 2 + arctan k))) D'
      ((fun k => π / 2 + arctan k) ⁻¹' GRange L) k := by
  obtain ⟨D', hD', hder, -, -⟩ := lemma_16_3_1_cut hL0 hL hk hz
  have hθk : HasDerivAt (fun k => π / 2 + arctan k) (1 / (1 + k ^ 2)) k :=
    (hasDerivAt_arctan k).const_add _
  have hcomp := hder.comp k hθk.hasDerivWithinAt (mapsTo_preimage _ _)
  refine ⟨D' * (1 / (1 + k ^ 2)), mul_pos hD' (by positivity), hcomp⟩

end AngledSofa.Paper.L1631G
