import SofaProof.Obtuse.PatternI.W2092Rev
import SofaProof.Obtuse.PatternI.W2092Struct
import SofaProof.FiveSofa.SliceAssembly

/-!
# The facts on `G_θ` for a sofa `sofaOfArm θ f`, from its contacts

`GobtuseFacts θ` (Proposition 19.3.2, Proposition 20.9.1, Proposition 13.3.5) and
`ApexRect2092` are statements about the cap `K* = K_{G_θ}` and the inner corners
`q_{G_θ}(u)` of `G_θ`. Both families of `G_θ` are specification sofas `sofaOfArm θ f`. For such
a sofa these objects are the ones of the construction (Section 13.2), once we know that the sofa
touches each outer wall.

* *Contacts* (Proposition 13.3.5: the outer arcs `c_α`, `c_β` lie on the boundary of `S`):
  `c_β(t) ∈ S` for `t ∈ [0, θ]`. By the reflection `σ` (Lemma 13.2.4(e)), also `c_α(t) ∈ S`.
  Then `h_S(α(t)) = y(t) · u_α(t)` and `h_S(β(t)) = y(t) · u_β(t)`, so the supporting hallways
  of `S` are the hallways of the construction, `W_S(t) = W(t)`, `q_S(t) = q(t)`, and
  `K_S ∖ N(K_S) = S` (Section 16.5.1, the identity `K ∖ N(K) = G_θ`).

From the contacts alone we get `isCap`, `eq_sdiff`, `symm`, and, with the initial value
`f(0) = 1/s` of an arm length (so `c_β(θ)` and `c_α(0)` lie on the floor, Lemma 13.3.2), the
field `floor`. With the height bound `q₂ ≤ 1` (the niche is below the ceiling), we also get
`top`. The field `regular` (Proposition 20.9.1) is kept as a hypothesis.

## Main statements

* `aval_eq_inner`, `bval_eq_inner`: the wall coordinates of `FiveSofa.Frame` as inner products.
* `ArmFacts`: the hypotheses on `f` (continuity, contacts, `f(0) = 1/s`, `q₂ ≤ 1`).
* `ArmFacts.supportFn_al`, `ArmFacts.supportFn_be`: tightness at the outer walls.
* `ArmFacts.wedgeS_eq`, `ArmFacts.nicheI_eq`, `ArmFacts.innerC_eq`.
* `ArmFacts.eq_sdiff`, `ArmFacts.isCap`, `ArmFacts.top`, `ArmFacts.floor`, `mem_reflect`.
* `ArmFacts.gobtuseFacts`: `GobtuseFacts θ` for `Gobtuse θ = sofaOfArm θ f`, given `regular`.
* `ArmFacts.apexRect`: the conclusion of `ApexRect2092` from bounds on `(Q1, Q2)` and the strict
  width inequalities `c_β₁(θ) < c_β₁(0)`, `c_α₁(θ) < c_α₁(0)`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.FiveSofa (aval bval InCap InWedge Y1 Y2 Q1 Q2 Ca1 Ca2 Cb1 Cb2 Mid)
open scoped RealInnerProductSpace

variable {θ : ℝ} {f : ℝ → ℝ}

theorem mk_zero (x y : ℝ) : (!₂[x, y] : ℝ²) 0 = x := by simp
theorem mk_one (x y : ℝ) : (!₂[x, y] : ℝ²) 1 = y := by simp

theorem mk_eta (p : ℝ²) : (!₂[p 0, p 1] : ℝ²) = p := by
  ext i; fin_cases i <;> simp

theorem aval_eq_inner (t : ℝ) (p : ℝ²) :
    aval θ f t (p 0) (p 1) = ⟪p, u (al θ t)⟫ - ⟪outerCorner θ f t, u (al θ t)⟫ := by
  simp only [aval, Y1, Y2, inner_u_al]; ring

theorem bval_eq_inner (t : ℝ) (p : ℝ²) :
    bval θ f t (p 0) (p 1) = ⟪p, u (be t)⟫ - ⟪outerCorner θ f t, u (be t)⟫ := by
  simp only [bval, Y1, Y2, inner_u_be]; ring

/-- **Lemma 13.2.4(e)** (symmetry): `σ(x, y) = (M − x, y)` maps the sofa to itself. -/
theorem mem_reflect (h0 : 0 < θ) (hs : sin θ ≠ 0) (hf : Continuous f) {p : ℝ²}
    (hp : p ∈ sofaOfArm θ f) : !₂[Mid θ f - p 0, p 1] ∈ sofaOfArm θ f := by
  rw [FiveSofa.mem_sofaOfArm_iff' h0 hs hf] at hp ⊢
  rw [mk_zero, mk_one]
  obtain ⟨⟨hy0, hy1, hc⟩, hw⟩ := hp
  refine ⟨⟨hy0, hy1, fun t ht => ?_⟩, fun t ht hW => ?_⟩
  · have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨a, b⟩ := hc (θ - t) ht'
    constructor
    · rw [FiveSofa.aval_eq_bval hf, sub_sub_cancel]; exact b
    · rw [FiveSofa.bval_eq_aval hf, sub_sub_cancel]; exact a
  · have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    apply hw (θ - t) ht'
    obtain ⟨a, b⟩ := hW
    rw [FiveSofa.aval_eq_bval hf, sub_sub_cancel] at a
    rw [FiveSofa.bval_eq_aval hf, sub_sub_cancel] at b
    exact ⟨b, a⟩

/-- The hypotheses on the arm `f` of a sofa `S = sofaOfArm θ f`, `0 < θ < π`:

* `cont`: `f` is continuous;
* `contact`: the contact points `c_β(t)` of the `β`-walls lie in `S` (Proposition 13.3.5);
* `init`: `f(0) sin θ = 1` (Definition 13.2.3), so that `c_β(θ)` lies on the floor;
* `height`: `q₂(t) ≤ 1` on `[0, θ]` (the niche lies below the ceiling). -/
structure ArmFacts (θ : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < θ
  lt : θ < π
  cont : Continuous f
  contact : ∀ t ∈ Icc 0 θ, !₂[Cb1 θ f t, Cb2 θ f t] ∈ sofaOfArm θ f
  init : f 0 * sin θ = 1
  height : ∀ t ∈ Icc 0 θ, Q2 θ f t ≤ 1

namespace ArmFacts

variable (A : ArmFacts θ f)
include A

theorem sin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi A.pos A.lt

theorem mem_classI : sofaOfArm θ f ∈ classI θ := sofaOfArm_mem_classI A.pos A.lt f

theorem isCompact : IsCompact (sofaOfArm θ f) := A.mem_classI.1

theorem subset_strip : sofaOfArm θ f ⊆ Hstrip := A.mem_classI.2.1

theorem mem_iff (p : ℝ²) :
    p ∈ sofaOfArm θ f ↔ InCap θ f (p 0) (p 1) ∧ ∀ t ∈ Icc 0 θ, ¬ InWedge θ f t (p 0) (p 1) :=
  FiveSofa.mem_sofaOfArm_iff' A.pos A.sin_pos.ne' A.cont p

/-- The contact points `c_α(t)` lie in `S`, by reflection. -/
theorem contact_al {t : ℝ} (ht : t ∈ Icc 0 θ) : !₂[Ca1 θ f t, Ca2 θ f t] ∈ sofaOfArm θ f := by
  have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h := mem_reflect A.pos A.sin_pos.ne' A.cont (A.contact (θ - t) ht')
  rw [mk_zero, mk_one, FiveSofa.Cb1_eq A.cont, FiveSofa.Cb2_eq A.cont, sub_sub_cancel,
    sub_sub_cancel] at h
  exact h

theorem nonempty : (sofaOfArm θ f).Nonempty := ⟨_, A.contact 0 ⟨le_rfl, A.pos.le⟩⟩

/-- Tightness at the `α`-walls: `h_S(α(t)) = y(t) · u_α(t)`. -/
theorem supportFn_al {t : ℝ} (ht : t ∈ Icc 0 θ) :
    supportFn (sofaOfArm θ f) (al θ t) = ⟪outerCorner θ f t, u (al θ t)⟫ := by
  apply le_antisymm
  · refine (supportFn_le_iff A.isCompact A.nonempty _ _).2 fun p hp => ?_
    have := (((A.mem_iff p).1 hp).1.2.2 t ht).1
    rw [aval_eq_inner] at this; linarith
  · have h1 := le_supportFn A.isCompact (A.contact_al ht) (al θ t)
    have h2 := aval_eq_inner (θ := θ) (f := f) t !₂[Ca1 θ f t, Ca2 θ f t]
    rw [mk_zero, mk_one, FiveSofa.aval_Ca_self] at h2
    linarith

/-- Tightness at the `β`-walls: `h_S(β(t)) = y(t) · u_β(t)`. -/
theorem supportFn_be {t : ℝ} (ht : t ∈ Icc 0 θ) :
    supportFn (sofaOfArm θ f) (be t) = ⟪outerCorner θ f t, u (be t)⟫ := by
  apply le_antisymm
  · refine (supportFn_le_iff A.isCompact A.nonempty _ _).2 fun p hp => ?_
    have := (((A.mem_iff p).1 hp).1.2.2 t ht).2
    rw [bval_eq_inner] at this; linarith
  · have h1 := le_supportFn A.isCompact (A.contact t ht) (be t)
    have h2 := bval_eq_inner (θ := θ) (f := f) t !₂[Cb1 θ f t, Cb2 θ f t]
    rw [mk_zero, mk_one, FiveSofa.bval_Cb_self] at h2
    linarith

/-- The wedges of `S` are the wedges of the construction. -/
theorem wedgeS_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    wedgeS θ (sofaOfArm θ f) t = {p | InWedge θ f t (p 0) (p 1)} := by
  ext p
  simp only [wedgeS, hpLt, mem_inter_iff, mem_ofPred_eq, InWedge, A.supportFn_al ht,
    A.supportFn_be ht, aval_eq_inner, bval_eq_inner]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

theorem nicheI_eq :
    nicheI θ (sofaOfArm θ f) = {p | ∃ t ∈ Icc 0 θ, InWedge θ f t (p 0) (p 1)} := by
  ext p
  simp only [nicheI, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, hp⟩; rw [A.wedgeS_eq ht] at hp; exact ⟨t, ht, hp⟩
  · rintro ⟨t, ht, hp⟩; exact ⟨t, ht, by rw [A.wedgeS_eq ht]; exact hp⟩

theorem capOf_inCap {p : ℝ²} (hp : p ∈ capOf θ (sofaOfArm θ f)) : InCap θ f (p 0) (p 1) := by
  obtain ⟨hP, hJ⟩ := hp
  refine ⟨hP.1, hP.2, fun t ht => ⟨?_, ?_⟩⟩
  · have := mem_iInter₂.1 hJ (al θ t) (al_mem_Jθ ht)
    change ⟪p, u (al θ t)⟫ ≤ _ at this
    rw [A.supportFn_al ht] at this
    rw [aval_eq_inner]; linarith
  · have := mem_iInter₂.1 hJ (be t) (be_mem_Jθ ht)
    change ⟪p, u (be t)⟫ ≤ _ at this
    rw [A.supportFn_be ht] at this
    rw [bval_eq_inner]; linarith

theorem nicheI_capOf_eq : nicheI θ (capOf θ (sofaOfArm θ f)) = nicheI θ (sofaOfArm θ f) :=
  nicheI_capOf A.isCompact A.nonempty A.subset_strip A.sin_pos A.pos.le

/-- **`K_S ∖ N(K_S) = S`** (Section 16.5.1, `K ∖ N(K) = G_θ`). -/
theorem eq_sdiff :
    sofaOfArm θ f = capOf θ (sofaOfArm θ f) \ nicheI θ (capOf θ (sofaOfArm θ f)) := by
  apply subset_antisymm (subset_capOf_sdiff_nicheI A.mem_classI A.nonempty A.sin_pos A.pos.le)
  rintro p ⟨hpc, hpn⟩
  rw [A.nicheI_capOf_eq, A.nicheI_eq] at hpn
  exact (A.mem_iff p).2 ⟨A.capOf_inCap hpc, fun t ht hw => hpn ⟨t, ht, hw⟩⟩

omit A in
theorem Cb2_zero : Cb2 θ f 0 = 1 := by simp [Cb2, FiveSofa.Y2_zero]

theorem supportFn_top : supportFn (sofaOfArm θ f) (π / 2) = 1 := by
  have h := A.contact 0 ⟨le_rfl, A.pos.le⟩
  exact supportFn_pi_div_two_eq_one A.isCompact A.subset_strip h (by rw [mk_one, Cb2_zero])

/-- `K_S` is a cap (Proposition 4.1.3). -/
theorem isCap : IsCapI θ (capOf θ (sofaOfArm θ f)) :=
  isCapI_capOf A.isCompact A.nonempty A.subset_strip A.sin_pos A.pos.le A.supportFn_top

/-- The top edge of `K_S` lies in `S`: the wedges stay below the apex `q₂ ≤ 1`. -/
theorem top {p : ℝ²} (hp : p ∈ capOf θ (sofaOfArm θ f)) (hp1 : p 1 = 1) :
    p ∈ sofaOfArm θ f := by
  refine (A.mem_iff p).2 ⟨A.capOf_inCap hp, fun t ht hw => ?_⟩
  have := FiveSofa.lt_Q2_of_inWedge A.pos A.lt ht hw
  linarith [A.height t ht]

theorem Cb2_self : Cb2 θ f θ = 0 := by
  simp only [Cb2, FiveSofa.Y2_self A.cont, sub_self]; linarith [A.init]

theorem Ca2_zero : Ca2 θ f 0 = 0 := by
  simp only [Ca2, FiveSofa.Y2_zero, sub_zero]; linarith [A.init]

/-- The floor of `K_S` is `[c_β₁(θ), c_α₁(0)] × {0}`. -/
theorem floor_bounds {p : ℝ²} (hp : p ∈ capOf θ (sofaOfArm θ f)) (hp1 : p 1 = 0) :
    Cb1 θ f θ ≤ p 0 ∧ p 0 ≤ Ca1 θ f 0 := by
  have hc := (A.capOf_inCap hp).2.2
  have hs := A.sin_pos
  constructor
  · have hb := (hc θ ⟨A.pos.le, le_rfl⟩).2
    rw [FiveSofa.bval_sub θ f θ _ _ (Cb1 θ f θ) (Cb2 θ f θ), FiveSofa.bval_Cb_self, A.Cb2_self,
      hp1] at hb
    nlinarith
  · have ha := (hc 0 ⟨le_rfl, A.pos.le⟩).1
    rw [FiveSofa.aval_sub θ f 0 _ _ (Ca1 θ f 0) (Ca2 θ f 0), FiveSofa.aval_Ca_self, A.Ca2_zero,
      hp1, sub_zero] at ha
    nlinarith

/-- The inner corner of `S` is the inner corner `q = (Q1, Q2)` of the construction. -/
theorem innerC_eq {t : ℝ} (ht : t ∈ Icc 0 θ) :
    innerC θ (sofaOfArm θ f) t = !₂[Q1 θ f t, Q2 θ f t] := by
  have hs := A.sin_pos.ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_lt_cos_of_nonneg_of_le_pi A.pos.le le_rfl A.lt
    rw [cos_pi] at this
    linarith
  have hO : outerC θ (sofaOfArm θ f) t = outerCorner θ f t :=
    eq_of_inner_u_al_u_be hs (by rw [inner_outerC_u_al hs, A.supportFn_al ht])
      (by rw [inner_outerC_u_be hs, A.supportFn_be ht])
  rw [innerC, hO, ← innerCorner_eq_sub_wθ hs hc, innerCorner]
  ext i; fin_cases i <;> simp [Q1, Q2, Y1, Y2]

end ArmFacts

/-- **`GobtuseFacts θ`** for `G_θ = sofaOfArm θ f`, from `ArmFacts` and regular closedness
(Proposition 20.9.1). -/
theorem ArmFacts.gobtuseFacts {θ : ℝ} {f : ℝ → ℝ} (A : ArmFacts θ f)
    (hG : Gobtuse θ = sofaOfArm θ f) (hreg : closure (interior (sofaOfArm θ f)) = sofaOfArm θ f) :
    GobtuseFacts θ := by
  have hs := A.sin_pos.ne'
  have hθ0 : θ ∈ Icc 0 θ := ⟨A.pos.le, le_rfl⟩
  have h00 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, A.pos.le⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hG]
  · exact A.isCap
  · exact A.eq_sdiff
  · exact hreg
  · refine ⟨Mid θ f / 2, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
    · have := mem_reflect A.pos hs A.cont hp
      rwa [show 2 * (Mid θ f / 2) = Mid θ f by ring]
    · have := mem_reflect A.pos hs A.cont hp
      rwa [mk_zero, mk_one, show Mid θ f - (2 * (Mid θ f / 2) - p 0) = p 0 by ring,
        mk_eta] at this
  · refine ⟨_, A.contact θ hθ0, _, A.contact_al h00, by rw [mk_one, A.Cb2_self],
      by rw [mk_one, A.Ca2_zero], fun p hp hp1 => ?_⟩
    rw [mk_zero, mk_zero]
    exact A.floor_bounds hp hp1
  · exact fun p hp hp1 => A.top hp hp1

/-- The data of `ApexRect2092` at `θ`, for `G_θ = sofaOfArm θ f`. The inputs are as follows.

* `hab`: the strict width inequality `c_β₁(θ) < c_β₁(0)` (Lemma 13.3.2: `x₀ − 2ℓ < x₀ − ℓ`).
* `hq`: for `t ∈ [0, θ]`, `c_β₁(0) ≤ q₁(t)` and `0 ≤ q₂(t) < 1`. This is the apex in the left
  part of the closed rectangle, from the height argument of Section 16.5.1 and (N1).

The corners are `(a, 0) = c_β(θ)`, `(b, 1) = c_β(0)`, `(c, 1) = c_α(θ)` and `(d, 0) = c_α(0)`.
The right-hand bounds follow by the reflection `σ`. -/
theorem ArmFacts.apexRect {θ : ℝ} {f : ℝ → ℝ} (A : ArmFacts θ f)
    (hG : Gobtuse θ = sofaOfArm θ f) (hab : Cb1 θ f θ < Cb1 θ f 0)
    (hq : ∀ t ∈ Icc 0 θ, Cb1 θ f 0 ≤ Q1 θ f t ∧ 0 ≤ Q2 θ f t ∧ Q2 θ f t < 1) :
    ∃ a b c d : ℝ, a < b ∧ c < d ∧
      !₂[a, 0] ∈ Gobtuse θ ∧ !₂[d, 0] ∈ Gobtuse θ ∧
      !₂[b, 1] ∈ Gobtuse θ ∧ !₂[c, 1] ∈ Gobtuse θ ∧
      ∀ w ∈ Icc 0 θ, b ≤ innerC θ (Gobtuse θ) w 0 ∧ innerC θ (Gobtuse θ) w 0 ≤ c ∧
        0 ≤ innerC θ (Gobtuse θ) w 1 ∧ innerC θ (Gobtuse θ) w 1 < 1 := by
  have hs := A.sin_pos.ne'
  have hθ0 : θ ∈ Icc 0 θ := ⟨A.pos.le, le_rfl⟩
  have h00 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, A.pos.le⟩
  have eb : Cb1 θ f 0 = Mid θ f - Ca1 θ f θ := by
    rw [FiveSofa.Cb1_eq A.cont, sub_zero]
  have ea : Cb1 θ f θ = Mid θ f - Ca1 θ f 0 := by
    rw [FiveSofa.Cb1_eq A.cont, sub_self]
  have hCa2 : Ca2 θ f θ = 1 := by simp [Ca2, FiveSofa.Y2_self A.cont]
  rw [hG]
  refine ⟨Cb1 θ f θ, Cb1 θ f 0, Ca1 θ f θ, Ca1 θ f 0, hab, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · have h := A.contact θ hθ0; rwa [A.Cb2_self] at h
  · have h := A.contact_al h00; rwa [A.Ca2_zero] at h
  · have h := A.contact 0 h00; rwa [Cb2_zero] at h
  · have h := A.contact_al hθ0; rwa [hCa2] at h
  · intro w hw
    have hw' : θ - w ∈ Icc 0 θ := ⟨by linarith [hw.2], by linarith [hw.1]⟩
    rw [A.innerC_eq hw, mk_zero, mk_one]
    obtain ⟨h1, h2, h3⟩ := hq w hw
    obtain ⟨h1', -, -⟩ := hq (θ - w) hw'
    rw [FiveSofa.Q1_sub hs A.cont] at h1'
    exact ⟨h1, by linarith, h2, h3⟩

end AngledSofa.Obtuse.PatternI
