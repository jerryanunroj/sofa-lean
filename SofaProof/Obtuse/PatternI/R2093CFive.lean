import SofaProof.Obtuse.PatternI.R2093CMain
import SofaProof.Obtuse.PatternI.W2092GMain

/-!
# The contacts of the five-phase sofa (proof of Lemma 20.9.3 on `(π/2, θ₂)`)

For `π/2 < θ < θ₂`, `G_θ = sofaOfArm θ f` with `f = armO θ`, the obtuse five-phase arm. From the
slice data `SliceHyp θ f φ ψ a b B` (`ObtuseMono/SliceArea.lean`), we build the `β`-contact family
`BetaFamily` of `R2093CAbs.lean`. The contact path is `c_β` on `[0, θ − φ]`, which ends at the
floor vertex `c_β(θ − φ)` (Lemma 13.3.2); `c_β` is at rest on the last phase `[θ − φ, θ]`.

The witness `W` of each contact is the `α`-contact point `c_α(t) = σ(c_β(θ − t))`, on the
`α`-wall at time `t`. It lies in `G_θ` by `ArmFacts.contact_al` (Proposition 13.3.5 with the
symmetry of Lemma 13.2.4(e)).

* **Tail contacts**, `0 < t < φ`: `(c_β(t), E_D(t))`. Here `c_β − E_D = u_β`, and the
  `α`-wall value at `E_D(t)` is `−1 − s² G(t) < −1`. The sign `G > 0` on `(0, ψ)` is the
  statement `E_D₂ < q₂` of the niche-boundary data, by `q₂ − E_D₂ = s G sin t`.
* **Core contacts**, `φ < t < θ − φ`: `(c_β(t), q(t))`. The points `q(t + h)`, `h ↓ 0`, lie
  strictly behind the `α`-wall at time `t`, because `q'(t) · u_α(t) = −s F(t) < 0`
  (equation (10.1), the reflected Lemma 19.3.3(a)). Here `F > 0` on the core.
* **Left bound**: the `β`-wall at `t = π/2` is the vertical line `x = c_β₁(π/2)`.
* **Cover**: the core intervals `(c_β₁(t), q₁(t))` cover `(c_β₁(π/2), M/2]`, because
  `q₁(θ/2) = M/2` and `q₁'(θ/2) < 0` (Lemma 13.2.4(b)), and `c_β₁(t) → c_β₁(π/2)` as
  `t → min(π/2, θ − φ)`.

Membership of `E_D` and `q` in `G_θ` uses the slice description `mem_sofaOfArm_iff'`
(Lemma 13.3.3) with the fields `rect`, `boxD`, `boxQ`, `clearD`, `clearQ` of `SigmaData`.

## Main statements

* `R2093.Five.betaFamily`: the `β`-contact family of `sofaOfArm θ f`, from `SliceHyp`.
* `R2093.gContacts_five`: `GContacts θ` for `π/2 < θ < θ₂`, from `ObtuseParameters`,
  `FiveValidity` and `ObtuseSigma`.
* `lem2093_of_five'`: **Lemma 20.9.3** from `GobtuseFacts` and the same five-phase inputs.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.R2093

open Real Set Sofa AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open AngledSofa.FiveSofa (aval bval InCap InWedge Y1 Y2 Q1 Q2 Ca1 Ca2 Cb1 Cb2 ED1 ED2 Mid Fa Ga)
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

/-! ## Inner products in the frame coordinates -/

theorem inner_sub_bval (θ : ℝ) (f : ℝ → ℝ) (t x y x' y' : ℝ) :
    ⟪!₂[x, y] - !₂[x', y'], nv (-t)⟫ = bval θ f t x y - bval θ f t x' y' := by
  simp only [inner_nv, bval, PiLp.sub_apply, sin_neg, cos_neg]; simp; ring

theorem inner_sub_aval (θ : ℝ) (f : ℝ → ℝ) (t x y x' y' : ℝ) :
    ⟪!₂[x, y] - !₂[x', y'], nv (θ - t)⟫ = aval θ f t x y - aval θ f t x' y' := by
  simp only [inner_nv, aval, PiLp.sub_apply]; simp; ring

namespace Five

variable {θ : ℝ} {f : ℝ → ℝ} {φ ψ a b : ℝ} {B : Set ℝ} (S : ObtuseMono.SliceHyp θ f φ ψ a b B)
include S

/-- The outer contact point `c_β(t)`. -/
abbrev cpt (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ² := !₂[Cb1 θ f t, Cb2 θ f t]

theorem hφχ : φ < θ - φ := by linarith [S.hφm]

/-! ## Membership -/

theorem mem_e {x : ℝ} (hx : x ∈ Icc 0 ψ) : !₂[ED1 θ f x, ED2 θ f x] ∈ sofaOfArm θ f := by
  rw [FiveSofa.mem_sofaOfArm_iff' S.h0 S.hs.ne' S.hf, mk_zero, mk_one]
  obtain ⟨h1, h2⟩ := S.D.boxD x hx
  exact ⟨S.D.rect _ h1 _ ⟨(S.D.ED2_mem hx).1, h2⟩, S.D.clearD x hx⟩

theorem mem_q_right {x : ℝ} (hx : x ∈ Icc (θ / 2) (θ - φ)) :
    !₂[Q1 θ f x, Q2 θ f x] ∈ sofaOfArm θ f := by
  rw [FiveSofa.mem_sofaOfArm_iff' S.h0 S.hs.ne' S.hf, mk_zero, mk_one]
  obtain ⟨h1, h2⟩ := S.D.boxQ x hx
  have h0 : 0 ≤ Q2 θ f x := S.D.ED2_pos.le.trans (S.D.Q2_core hx).1
  exact ⟨S.D.rect _ h1 _ ⟨h0, h2⟩, S.D.clearQ x hx⟩

theorem mem_q {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) : !₂[Q1 θ f x, Q2 θ f x] ∈ sofaOfArm θ f := by
  rcases le_total (θ / 2) x with h | h
  · exact mem_q_right S ⟨h, hx.2⟩
  · have hm := mem_q_right S (x := θ - x) ⟨by linarith, by linarith [hx.1]⟩
    have := mem_reflect S.h0 S.hs.ne' S.hf hm
    rwa [mk_zero, mk_one, FiveSofa.Q1_sub S.hs.ne' S.hf, FiveSofa.Q2_sub S.hs.ne' S.hf,
      sub_sub_cancel] at this

theorem mem_c {t : ℝ} (ht : t ∈ Icc 0 (θ - φ)) : cpt θ f t ∈ sofaOfArm θ f :=
  S.contact ⟨ht.1, ht.2.trans S.χ_lt.le⟩

/-- The witness `W = c_α(t)`: it lies in `G_θ` and on the `α`-wall at time `t`. -/
theorem mem_ca {t : ℝ} (ht : t ∈ Icc 0 θ) : !₂[Ca1 θ f t, Ca2 θ f t] ∈ sofaOfArm θ f :=
  S.armFacts.contact_al ht

theorem mem_reflect' {p : ℝ²} (hp : p ∈ sofaOfArm θ f) :
    refl (Mid θ f / 2) p ∈ sofaOfArm θ f := by
  have := mem_reflect S.h0 S.hs.ne' S.hf hp
  have e : refl (Mid θ f / 2) p = !₂[Mid θ f - p 0, p 1] := by
    unfold refl; rw [show 2 * (Mid θ f / 2) = Mid θ f by ring]
  rwa [e]

/-! ## The signs of `G` on the tail and of `F` on the core -/

/-- `G > 0` on `(0, ψ)`, from `E_D₂ < q₂` and `q₂ − E_D₂ = s G sin t`. -/
theorem Ga_pos_tail {t : ℝ} (ht : t ∈ Ioo 0 ψ) : 0 < f (θ - t) - tan (θ / 2) := by
  have hs := S.hs
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, S.D.hψθ, S.hπ])
  have hb := S.D.ED_below t ht
  have e := FiveSofa.Q2_sub_ED2 (f := f) hs.ne' t
  have hG : 0 < Ga θ f t := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hs hst).le hc]
  rw [Ga] at hG
  exact (div_pos_iff_of_pos_right hs).1 hG

/-- `f(θ − t) > tan(θ/2)` on the core. -/
theorem Ga_pos_core {t : ℝ} (ht : t ∈ Icc φ (θ - φ)) : 0 < f (θ - t) - tan (θ / 2) := by
  have := S.hF (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [Fa] at this
  exact (div_pos_iff_of_pos_right S.hs).1 this

/-! ## The contacts -/

theorem unit_e (t : ℝ) :
    ⟪cpt θ f t - !₂[ED1 θ f t, ED2 θ f t], nv (-t)⟫ = 1 := by
  rw [inner_sub_bval θ f, FiveSofa.bval_Cb_self, FiveSofa.bval_ED_self]; ring

theorem unit_q (t : ℝ) :
    ⟪cpt θ f t - !₂[Q1 θ f t, Q2 θ f t], nv (-t)⟫ = 1 := by
  rw [inner_sub_bval θ f, FiveSofa.bval_Cb_self, FiveSofa.bval_Q_self]; ring

/-- **Tail contacts** (`0 < t < φ`). -/
theorem tail_contact {t : ℝ} (ht : t ∈ Ioo 0 φ) :
    BetaContact θ (sofaOfArm θ f) t (cpt θ f t) !₂[ED1 θ f t, ED2 θ f t] := by
  have hφχ := hφχ S
  have hφψ := S.hφψ
  have htθ : t ∈ Icc 0 θ := ⟨ht.1.le, by linarith [ht.2, S.χ_lt]⟩
  refine ⟨⟨ht.1, by linarith [ht.2, S.χ_lt]⟩, mem_c S ⟨ht.1.le, by linarith [ht.2]⟩,
    unit_e S t, ⟨_, mem_ca S htθ, subset_closure ⟨mem_e S ⟨ht.1.le, by linarith [ht.2]⟩, ?_⟩⟩⟩
  rw [inner_sub_aval θ f, FiveSofa.aval_Ca_self, FiveSofa.aval_ED_self S.hs.ne']
  have := Ga_pos_tail S ⟨ht.1, by linarith [ht.2]⟩
  nlinarith [S.hs]

/-- **Core contacts** (`φ < t < θ − φ`). -/
theorem core_contact {t : ℝ} (ht : t ∈ Ioo φ (θ - φ)) :
    BetaContact θ (sofaOfArm θ f) t (cpt θ f t) !₂[Q1 θ f t, Q2 θ f t] := by
  have hφ := S.hφ
  have hs := S.hs
  have htθ : t ∈ Icc 0 θ := ⟨by linarith [ht.1], by linarith [ht.2, S.χ_lt]⟩
  refine ⟨⟨by linarith [ht.1], by linarith [ht.2, S.χ_lt]⟩,
    mem_c S ⟨by linarith [ht.1], ht.2.le⟩, unit_q S t, ⟨_, mem_ca S htθ, ?_⟩⟩
  -- `g(s) = A_{q(s)}(t) + 1`, with `g(t) = 0` and `g'(t) = −s F(t) < 0`
  set g : ℝ → ℝ := fun s => aval θ f t (Q1 θ f s) (Q2 θ f s) + 1 with hg
  have hg0 : g t = 0 := by simp only [hg, FiveSofa.aval_Q_self hs.ne']; ring
  have hgd : HasDerivAt g (-(Fa θ f t * sin θ)) t := by
    have h := ((((FiveSofa.hasDerivAt_Q1 hs.ne' S.hf t).sub_const (Y1 θ f t)).mul_const
      (sin (θ - t))).add (((FiveSofa.hasDerivAt_Q2 hs.ne' S.hf t).sub_const
      (Y2 θ f t)).mul_const (cos (θ - t)))).add_const 1
    refine h.congr_deriv ?_
    have hsum : cos t * sin (θ - t) + sin t * cos (θ - t) = sin θ := by
      have h := sin_add t (θ - t); rw [add_sub_cancel] at h; linarith
    linear_combination (-Fa θ f t) * hsum
  have hF := S.hF t ⟨ht.1.le, ht.2.le⟩
  have hev := eventually_neg_right hgd hg0 (by nlinarith [mul_pos hF hs])
  have hq : Continuous fun s => (!₂[Q1 θ f s, Q2 θ f s] : ℝ²) :=
    ThreeSofa.continuous_vec2 (FiveSofa.continuous_Q1 S.hf) (FiveSofa.continuous_Q2 S.hf)
  have hlim : Tendsto (fun s => (!₂[Q1 θ f s, Q2 θ f s] : ℝ²)) (𝓝[>] t)
      (𝓝 !₂[Q1 θ f t, Q2 θ f t]) := (hq.tendsto t).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [hev, Ioo_mem_nhdsGT ht.2] with s hs' hsI
  refine ⟨mem_q S ⟨by linarith [ht.1, hsI.1], hsI.2.le⟩, ?_⟩
  rw [inner_sub_aval θ f, FiveSofa.aval_Ca_self]
  simp only [hg] at hs'
  linarith

/-! ## The leftmost point and the cover -/

theorem left_bound (hθ : π / 2 ≤ θ) {p : ℝ²} (hp : p ∈ sofaOfArm θ f) :
    Cb1 θ f (π / 2) ≤ p 0 := by
  rw [FiveSofa.mem_sofaOfArm_iff' S.h0 S.hs.ne' S.hf] at hp
  have h := (hp.1.2.2 (π / 2) ⟨by linarith [pi_pos], hθ⟩).2
  simp only [bval, sin_pi_div_two, cos_pi_div_two, mul_one, mul_zero, add_zero] at h
  simp only [Cb1, cos_pi_div_two, mul_zero, sub_zero]
  linarith

/-- `c_β₁(t) < q₁(t)` on the part `[φ, π/2]` of the core. -/
theorem Cb1_lt_Q1 {t : ℝ} (ht : t ∈ Icc φ (θ - φ)) (ht2 : t ≤ π / 2) :
    Cb1 θ f t < Q1 θ f t := by
  have hG := Ga_pos_core S ht
  have h0 : 0 < t := S.hφ.trans_le ht.1
  have hst := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hct := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ht2⟩
  simp only [Cb1, Q1]
  nlinarith [mul_nonneg hG.le hct]

theorem cover (hθ : π / 2 ≤ θ) {y : ℝ} (hy : y ∈ Ioc (Cb1 θ f (π / 2)) (Mid θ f / 2)) :
    ∃ t P Q, BetaContact θ (sofaOfArm θ f) t P Q ∧ min (P 0) (Q 0) < y ∧
      y < max (P 0) (Q 0) := by
  have hφ := S.hφ
  have hφm := S.hφm
  have hs := S.hs
  have hπ := S.hπ
  set τ := min (π / 2) (θ - φ) with hτ
  have hτ1 : τ ≤ π / 2 := min_le_left _ _
  have hτ2 : τ ≤ θ - φ := min_le_right _ _
  have hmτ : θ / 2 < τ := lt_min (by linarith) S.m_lt_χ
  -- `c_β₁(τ) = c_β₁(π/2)`
  have hCτ : Cb1 θ f τ = Cb1 θ f (π / 2) := by
    rcases le_total (π / 2) (θ - φ) with h | h
    · rw [hτ, min_eq_left h]
    · rw [hτ, min_eq_right h, (S.Cb_rest ⟨h, hθ⟩).1]
  -- `q₁ > M/2` just before `θ/2`
  have hc2 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hF := S.hF (θ / 2) ⟨by linarith, by linarith [S.m_lt_χ]⟩
  have hGF : Ga θ f (θ / 2) = Fa θ f (θ / 2) := by
    rw [FiveSofa.Ga_eq, show θ - θ / 2 = θ / 2 by ring]
  have hqd : HasDerivAt (fun s => Q1 θ f s - Mid θ f / 2)
      (-(Ga θ f (θ / 2) * cos (θ - θ / 2)) - Fa θ f (θ / 2) * cos (θ / 2)) (θ / 2) :=
    (FiveSofa.hasDerivAt_Q1 hs.ne' S.hf (θ / 2)).sub_const _
  have hev := eventually_pos_left hqd (by simp [S.D.Q1_half]) (by
    rw [hGF, show θ - θ / 2 = θ / 2 by ring]; nlinarith [mul_pos hF hc2])
  obtain ⟨t₂, ht₂, ht₂I⟩ := (hev.and (Ioo_mem_nhdsLT (show φ < θ / 2 from hφm))).exists
  -- `c_β₁ < y` just before `τ`
  have hev' : ∀ᶠ s in 𝓝[<] τ, Cb1 θ f s < y :=
    nhdsWithin_le_nhds ((FiveSofa.continuous_Cb1 S.hf).continuousAt.eventually_lt
      continuousAt_const (by rw [hCτ]; exact hy.1))
  obtain ⟨t₃, ht₃, ht₃I⟩ := (hev'.and (Ioo_mem_nhdsLT hmτ)).exists
  have hlr : ∀ t ∈ Icc t₂ t₃, Cb1 θ f t < Q1 θ f t := fun t ht =>
    Cb1_lt_Q1 S ⟨by linarith [ht.1, ht₂I.1], by linarith [ht.2, ht₃I.2]⟩
      (by linarith [ht.2, ht₃I.2])
  obtain ⟨t, ht, hl, hr⟩ := exists_between_of_cont (FiveSofa.continuous_Cb1 S.hf)
    (FiveSofa.continuous_Q1 S.hf) (by linarith [ht₂I.2, ht₃I.1]) hlr (y := y)
    (by have : 0 < Q1 θ f t₂ - Mid θ f / 2 := ht₂; linarith [hy.2]) ht₃
  have htI : t ∈ Ioo φ (θ - φ) := ⟨by linarith [ht.1, ht₂I.1], by linarith [ht.2, ht₃I.2]⟩
  refine ⟨t, _, _, core_contact S htI, ?_, ?_⟩
  · simp; exact Or.inl hl
  · simp; exact Or.inr hr

/-- **The `β`-contact family of the five-phase sofa.** -/
theorem betaFamily (hθ : π / 2 ≤ θ) :
    BetaFamily θ (sofaOfArm θ f) (Mid θ f / 2) (Cb1 θ f (π / 2)) (θ - φ) φ (cpt θ f) where
  θ_lt := S.hπ
  compact := S.armFacts.isCompact
  subset := S.armFacts.subset_strip
  symm := fun p hp => mem_reflect' S hp
  ψ_pos := S.χ_pos
  ψ_le := S.χ_lt.le
  t₁_mem := ⟨S.hφ, hφχ S⟩
  cont := (ThreeSofa.continuous_vec2 (FiveSofa.continuous_Cb1 S.hf)
    (FiveSofa.continuous_Cb2 S.hf)).continuousOn
  mem := fun t ht => mem_c S ht
  floor := by simp [S.Cb2_χ]
  contact := fun t ht htm => by
    rcases lt_or_gt_of_ne htm with h | h
    · exact ⟨_, tail_contact S ⟨ht.1, h⟩⟩
    · exact ⟨_, core_contact S ⟨h, ht.2⟩⟩
  left := fun p hp => left_bound S hθ hp
  cover := fun y hy => cover S hθ hy

end Five

/-- **The contacts of `G_θ` on `(π/2, θ₂)`** (proof of Lemma 20.9.3 for the five-phase sofa),
from the niche-boundary data (`ObtuseSigma`, Theorem 13.5.4) and the validity conditions
(`FiveValidity`). -/
theorem gContacts_five (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
    (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) :
    ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → GContacts θ := by
  intro θ h0 h2
  obtain ⟨a, b, D⟩ := hσ θ h0 h2
  have S := ObtuseMono.sliceHyp_branch po hfv ⟨h0, h2⟩ D
  unfold GContacts
  rw [ObtuseMono.Gobtuse_eq_armO h2]
  exact (Five.betaFamily S h0.le).contactData

end R2093

open Real

/-- **Lemma 20.9.3** (rigidity under horizontal contraction), from `GobtuseFacts`
(Propositions 13.3.5, 19.3.2, 20.9.1) and the five-phase inputs (`ObtuseSigma`,
Theorem 13.5.4; `FiveValidity`). The contacts are proved on both ranges. -/
theorem lem2093_of_five' (hF : ∀ θ, π / 2 < θ → θ ≤ θc → GobtuseFacts θ)
    (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
    (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) : Lem2093 :=
  lem2093_of_five hF (R2093.gContacts_five po hfv hσ)

/-- **Lemma 20.9.3** from the five-phase inputs and Proposition 20.9.1 (`Reg2091`). -/
theorem lem2093_of_reg (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
    (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) (hreg : Reg2091) : Lem2093 :=
  lem2093_of_five' (gobtuseFacts_of po hfv hσ hreg) po hfv hσ

end AngledSofa.Obtuse.PatternI
