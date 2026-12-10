import SofaProof.Obtuse.PatternI.S1931Main
import SofaProof.Acute.FiveTailsProof

/-!
# The tails of the reference triple (Lemma 19.3.3(c), Section 19.3.1)

For an arm `f` with contact density `ρ` (`BetaDensity θ f ρ E`), write `S = sofaOfArm θ f`,
`K = capOf θ S`, `B = Bcut θ φ K`, `D = Dcut θ φ K`, `χ = θ − φ` and `T = θ − ψ`. Under the tail
hypotheses `TailD θ φ ψ f ρ E`:

* the tail `E_D|_{[0, ψ]}` lies in the cap and clears every `β`-wall `t ∈ [0, χ]`
  (Lemma 19.3.3(b) and (G2), (G3) of Proposition 19.3.2), and
* it ends at the inner corner, `E_D(ψ) = q(χ)`,

we identify `D` exactly as in the proof of "(S3)" of Theorem 10.4.1 (`Acute/FiveTailsProof.lean`):
the normal `−u_{β(t)}` supports `D` at `E_D(min(t, ψ))`, the faces are single points for
`t ∈ (0, χ)`, `Y_D = v⁻_D(β(χ) + π) = q(χ)`, and `σ̆_D = (1 − ρ) 1_{(0, ψ)} dt`. The `B` side
is the mirror image, with `E_B(x) = σ(E_D(θ − x))`.

The only new point compared with the acute case is the empty gap `ψ = χ` of the three-phase
family (`T = φ`): there the corner argument for `Y_D` uses the one-sided derivative of
`s ↦ (Y_D − y(s)) · u_β(s)` at the end `s = χ` (`deriv_nonpos_of_min_right`) in place of the
strict sinusoid inequality on the gap.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.FiveSofa (aval bval InCap InWedge Y1 Y2 Q1 Q2 Ca1 Ca2 Cb1 Cb2 Mid Fa Ga ED1 ED2
  EB1 EB2 aval_EB_self bval_ED_self aval_Q_self bval_Q_self sinusoid_comb sinusoid_comb'
  supportFn_eq_of_max inner_u_al_pi inner_v_al_pi inner_u_be_pi inner_v_be_pi)
open scoped RealInnerProductSpace Interval ENNReal

/-! ## One-sided extremum at an endpoint -/

/-- A minimum at the left end of `[x, b]` forces a nonnegative derivative. -/
theorem deriv_nonneg_of_min_left {g : ℝ → ℝ} {d x b : ℝ} (hxb : x < b)
    (hg : ∀ y ∈ Icc x b, g x ≤ g y) (hd : HasDerivAt g d x) : 0 ≤ d := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)).1
    hd.hasDerivWithinAt
  refine ge_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsGT hxb] with y hy
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hg y ⟨hy.1.le, hy.2.le⟩)) (sub_nonneg.2 hy.1.le)

/-- A minimum at the right end of `[a, x]` forces a nonpositive derivative. -/
theorem deriv_nonpos_of_min_right {g : ℝ → ℝ} {d a x : ℝ} (hax : a < x)
    (hg : ∀ y ∈ Icc a x, g x ≤ g y) (hd : HasDerivAt g d x) : d ≤ 0 := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio x) (lt_irrefl x)).1
    hd.hasDerivWithinAt
  refine le_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsLT hax] with y hy
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hg y ⟨hy.1.le, hy.2.le⟩))
    (sub_nonpos.2 hy.2.le)

/-- Two coordinates determine a point. -/
theorem eq_mk_of {p : ℝ²} {x y : ℝ} (h0 : p 0 = x) (h1 : p 1 = y) : p = !₂[x, y] := by
  ext i; fin_cases i
  · simpa using h0
  · simpa using h1

/-! ## The tail hypotheses -/

/-- The hypotheses on the `D`-tail `E_D|_{[0, ψ]}` of the sofa `sofaOfArm θ f` with contact
density `ρ`, at the cut `φ` (so `χ = θ − φ`): it lies in the cap, clears the `β`-walls on
`[0, χ]`, ends at `q(χ)`, and `ρ ≤ 1` along it. -/
structure TailD (θ φ ψ : ℝ) (f ρ : ℝ → ℝ) (E : Set ℝ) : Prop where
  dens : BetaDensity θ f ρ E
  hφ0 : 0 ≤ φ
  hψ0 : 0 < ψ
  hψχ : ψ ≤ θ - φ
  mem : ∀ x ∈ Icc 0 ψ, InCap θ f (ED1 θ f x) (ED2 θ f x)
  clear : ∀ t ∈ Icc 0 (θ - φ), ∀ x ∈ Icc 0 ψ, -1 ≤ bval θ f t (ED1 θ f x) (ED2 θ f x)
  join1 : ED1 θ f ψ = Q1 θ f (θ - φ)
  join2 : ED2 θ f ψ = Q2 θ f (θ - φ)
  le_one : ∀ x ∈ Ioo 0 ψ, ρ x ≤ 1

/-- The length density of the `D`-tail: `(1 − ρ) 𝟙_{t < ψ}`. -/
def wD (ψ : ℝ) (ρ : ℝ → ℝ) (t : ℝ) : ℝ := (Iio ψ).indicator (fun t => 1 - ρ t) t

/-- The length density of the `B`-tail: `(1 − ρ(θ − t)) 𝟙_{t > θ − ψ}`. -/
def wB (θ ψ : ℝ) (ρ : ℝ → ℝ) (t : ℝ) : ℝ := (Ioi (θ - ψ)).indicator (fun t => 1 - ρ (θ - t)) t

/-- The reflection `σ(x, y) = (M − x, y)` maps the cap to itself. -/
theorem inCap_reflect {θ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) {x y : ℝ}
    (h : InCap θ f x y) : InCap θ f (Mid θ f - x) y := by
  obtain ⟨hy0, hy1, hc⟩ := h
  refine ⟨hy0, hy1, fun t ht => ?_⟩
  have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨a, b⟩ := hc (θ - t) ht'
  constructor
  · rw [FiveSofa.aval_eq_bval hf, sub_sub_cancel]; exact b
  · rw [FiveSofa.bval_eq_aval hf, sub_sub_cancel]; exact a

namespace TailD

variable {θ φ ψ : ℝ} {f ρ : ℝ → ℝ} {E : Set ℝ} (H : TailD θ φ ψ f ρ E)
include H

set_option linter.unusedSectionVars false

local notation "𝒦" => capOf θ (sofaOfArm θ f)

local notation "𝔇" => Dcut θ φ (capOf θ (sofaOfArm θ f))

local notation "𝔅" => Bcut θ φ (capOf θ (sofaOfArm θ f))

theorem A : ArmFacts θ f := H.dens.arm

theorem hs : 0 < sin θ := H.A.sin_pos

theorem hf : Continuous f := H.A.cont

theorem hθ : 0 < θ := H.A.pos

theorem hπ : θ < π := H.A.lt

theorem hφθ : φ < θ := by linarith [H.hψ0, H.hψχ]

theorem hasDerivAt_ED1 {t : ℝ} (ht : t ∈ Ioo 0 θ) (hE : t ∉ E) :
    HasDerivAt (ED1 θ f) ((1 - ρ t) * cos t) t :=
  ((H.dens.d1 t ht hE).add (hasDerivAt_sin t)).congr_deriv (by ring)

theorem hasDerivAt_ED2 {t : ℝ} (ht : t ∈ Ioo 0 θ) (hE : t ∉ E) :
    HasDerivAt (ED2 θ f) ((1 - ρ t) * sin t) t :=
  ((H.dens.d2 t ht hE).sub (hasDerivAt_cos t)).congr_deriv (by ring)

/-! ## The body `D_K` -/

theorem mem_Dcut {p : ℝ²} :
    p ∈ 𝔇 ↔ InCap θ f (p 0) (p 1) ∧ ∀ t ∈ Icc 0 (θ - φ), -1 ≤ bval θ f t (p 0) (p 1) := by
  simp only [Dcut, mem_inter_iff, mem_iInter₂, hpD, mem_ofPred_eq]
  rw [H.A.mem_K_iff]
  refine and_congr_right fun _ => forall₂_congr fun t ht => ?_
  rw [H.A.supportFn_K_be ⟨ht.1, by linarith [ht.2, H.hφ0]⟩, bval_eq_inner]
  constructor <;> intro h <;> linarith

theorem isCompact_Dcut : IsCompact 𝔇 :=
  H.A.isCompact_K.inter_right (isClosed_biInter fun _ _ =>
    isClosed_le continuous_const (continuous_id.inner continuous_const))

theorem convex_Dcut : Convex ℝ 𝔇 := by
  refine (convex_capOf θ _).inter (convex_iInter₂ fun t _ => ?_)
  intro x hx y hy a b ha hb hab
  simp only [hpD, mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  have hc : supportFn 𝒦 (be t) - 1 = a * (supportFn 𝒦 (be t) - 1) + b * (supportFn 𝒦 (be t) - 1) :=
    by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem ED_mem_Dcut {x : ℝ} (hx : x ∈ Icc 0 ψ) : (!₂[ED1 θ f x, ED2 θ f x] : ℝ²) ∈ 𝔇 := by
  rw [H.mem_Dcut, mk_zero, mk_one]
  exact ⟨H.mem x hx, fun t ht => H.clear t ht x hx⟩

theorem Dcut_nonempty : (𝔇).Nonempty := ⟨_, H.ED_mem_Dcut ⟨le_rfl, H.hψ0.le⟩⟩

theorem qχ_eq_ED :
    (!₂[Q1 θ f (θ - φ), Q2 θ f (θ - φ)] : ℝ²) = !₂[ED1 θ f ψ, ED2 θ f ψ] := by
  rw [H.join1, H.join2]

/-- `−u_{β(t)}` supports `D` at `E_D(min(t, ψ))` for `t ∈ [0, χ]`. -/
theorem bval_PD_le {t : ℝ} (ht : t ∈ Icc 0 (θ - φ)) {p : ℝ²} (hp : p ∈ 𝔇) :
    bval θ f t (ED1 θ f (min t ψ)) (ED2 θ f (min t ψ)) ≤ bval θ f t (p 0) (p 1) := by
  have hpD := (H.mem_Dcut.1 hp).2
  rcases le_total t ψ with h | h
  · rw [min_eq_left h, bval_ED_self]; exact hpD t ht
  rw [min_eq_right h]
  set χ := θ - φ
  set w0 := p 0 - ED1 θ f ψ
  set w1 := p 1 - ED2 θ f ψ
  have hB : ∀ r, bval θ f r (p 0) (p 1) - bval θ f r (ED1 θ f ψ) (ED2 θ f ψ) =
      -(w0 * sin r) + w1 * cos r := fun r => by simp only [bval, w0, w1]; ring
  have hBψ : 0 ≤ -(w0 * sin ψ) + w1 * cos ψ := by
    rw [← hB, bval_ED_self]
    linarith [hpD ψ ⟨H.hψ0.le, H.hψχ⟩]
  have hBχ : 0 ≤ -(w0 * sin χ) + w1 * cos χ := by
    rw [← hB, H.join1, H.join2, bval_Q_self]
    linarith [hpD χ ⟨by linarith [H.hφθ], le_rfl⟩]
  have hc := sinusoid_comb' w0 w1 ψ t χ
  rcases h.lt_or_eq with h' | h'
  · have h1 : 0 < sin (χ - ψ) := sin_pos_of_pos_of_lt_pi (by linarith [ht.2])
      (by linarith [H.hπ, H.hφ0, H.hψ0])
    have h2 : 0 ≤ sin (χ - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2])
      (by linarith [H.hπ, H.hφ0, H.hψ0])
    have h3 : 0 ≤ sin (t - ψ) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [H.hπ, ht.2, H.hφ0, H.hψ0])
    have : 0 ≤ -(w0 * sin t) + w1 * cos t := by
      by_contra hneg
      push Not at hneg
      nlinarith [mul_nonneg h2 hBψ, mul_nonneg h3 hBχ, mul_pos h1 (neg_pos.2 hneg)]
    linarith [hB t]
  · subst h'; linarith [hB ψ]

/-- The support value of `D` on the normals `−u_{β(t)}`, `t ∈ [0, χ]`. -/
theorem supportFn_Dcut {t : ℝ} (ht : t ∈ Icc 0 (θ - φ)) :
    supportFn 𝔇 (be t + π) =
      -(-(ED1 θ f (min t ψ) * sin t) + ED2 θ f (min t ψ) * cos t) := by
  have hP := H.ED_mem_Dcut (x := min t ψ) ⟨le_min ht.1 H.hψ0.le, min_le_right _ _⟩
  rw [supportFn_eq_of_max hP, inner_u_be_pi, mk_zero, mk_one]
  intro p hp
  have := H.bval_PD_le ht hp
  rw [inner_u_be_pi, inner_u_be_pi, mk_zero, mk_one]
  unfold bval at this
  linarith

/-- The envelope argument on the `D`-tail: the face of `D` on the normal `−u_{β(t)}`,
`t ∈ (0, χ)`, is `{E_D(t)}` whenever `E_D(t)` is on it. -/
theorem face_Dcut_early {t : ℝ} (ht : t ∈ Ioo 0 (θ - φ)) {p : ℝ²} (hp : p ∈ 𝔇)
    (hpt : bval θ f t (p 0) (p 1) = -1) : p = !₂[ED1 θ f t, ED2 θ f t] := by
  set x := p 0
  set y := p 1
  have hpD := (H.mem_Dcut.1 hp).2
  have hle : ∀ s ∈ Icc 0 (θ - φ), (fun s => -bval θ f s x y) s ≤ (fun s => -bval θ f s x y) t :=
    fun s hs => by simp only [hpt]; linarith [hpD s hs]
  have hD0 := FiveSofa.RA.deriv_eq_zero_of_max_Icc ht hle
    (ArmFacts.hasDerivAt_bval H.hs.ne' H.hf x y t).neg
  have hD : -f (θ - t) - (x - Y1 θ f t) * cos t - (y - Y2 θ f t) * sin t = 0 :=
    neg_eq_zero.1 hD0
  have hpy := sin_sq_add_cos_sq t
  unfold bval at hpt
  refine eq_mk_of ?_ ?_
  · simp only [ED1, Cb1]
    linear_combination -sin t * hpt - cos t * hD - (x - Y1 θ f t) * hpy
  · simp only [ED2, Cb2]
    linear_combination cos t * hpt - sin t * hD - (y - Y2 θ f t) * hpy

/-- The corner: the face of `D` on the normal `−u_{β(t)}`, `t ∈ (ψ, χ)`, is `{q(χ)}`. -/
theorem face_Dcut_mid {t : ℝ} (ht : t ∈ Ioo ψ (θ - φ)) {p : ℝ²} (hp : p ∈ 𝔇)
    (hpt : bval θ f t (p 0) (p 1) = bval θ f t (ED1 θ f ψ) (ED2 θ f ψ)) :
    p = !₂[ED1 θ f ψ, ED2 θ f ψ] := by
  have hpD := (H.mem_Dcut.1 hp).2
  set χ := θ - φ
  set w0 := p 0 - ED1 θ f ψ
  set w1 := p 1 - ED2 θ f ψ
  have hB : ∀ r, bval θ f r (p 0) (p 1) - bval θ f r (ED1 θ f ψ) (ED2 θ f ψ) =
      -(w0 * sin r) + w1 * cos r := fun r => by simp only [bval, w0, w1]; ring
  have hBψ : 0 ≤ -(w0 * sin ψ) + w1 * cos ψ := by
    rw [← hB, bval_ED_self]
    linarith [hpD ψ ⟨H.hψ0.le, H.hψχ⟩]
  have hBχ : 0 ≤ -(w0 * sin χ) + w1 * cos χ := by
    rw [← hB, H.join1, H.join2, bval_Q_self]
    linarith [hpD χ ⟨by linarith [H.hφθ], le_rfl⟩]
  have hBt : -(w0 * sin t) + w1 * cos t = 0 := by rw [← hB]; linarith
  have hc := sinusoid_comb' w0 w1 ψ t χ
  have h1 : 0 < sin (χ - ψ) := sin_pos_of_pos_of_lt_pi (by linarith [ht.1, ht.2])
    (by linarith [H.hπ, H.hφ0, H.hψ0])
  have h2 : 0 < sin (χ - t) := sin_pos_of_pos_of_lt_pi (by linarith [ht.2])
    (by linarith [H.hπ, H.hφ0, H.hψ0, ht.1])
  have h3 : 0 < sin (t - ψ) := sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
    (by linarith [H.hπ, ht.2, H.hφ0, H.hψ0])
  rw [hBt, mul_zero] at hc
  have e1 : -(w0 * sin ψ) + w1 * cos ψ = 0 := by
    nlinarith [mul_nonneg h2.le hBψ, mul_nonneg h3.le hBχ]
  have e2 : -(w0 * sin χ) + w1 * cos χ = 0 := by
    nlinarith [mul_nonneg h2.le hBψ, mul_nonneg h3.le hBχ]
  have hdet : sin (χ - ψ) = sin χ * cos ψ - cos χ * sin ψ := sin_sub χ ψ
  have hw0 : w0 * sin (χ - ψ) = 0 := by
    rw [hdet]; linear_combination cos χ * e1 - cos ψ * e2
  have hw1 : w1 * sin (χ - ψ) = 0 := by
    rw [hdet]; linear_combination sin χ * e1 - sin ψ * e2
  have hw0' : w0 = 0 := (mul_eq_zero.1 hw0).resolve_right h1.ne'
  have hw1' : w1 = 0 := (mul_eq_zero.1 hw1).resolve_right h1.ne'
  exact eq_mk_of (by linarith) (by linarith)

/-- `v⁺_D(β(t) + π) = E_D(min(t, ψ))` for `t ∈ (0, χ)`. -/
theorem vtxP_Dcut {t : ℝ} (ht : t ∈ Ioo 0 (θ - φ)) :
    vtxP 𝔇 (be t + π) = !₂[ED1 θ f (min t ψ), ED2 θ f (min t ψ)] := by
  have h := vtxP_mem_edge H.isCompact_Dcut H.Dcut_nonempty (be t + π)
  rw [mem_edge_iff, H.supportFn_Dcut (Ioo_subset_Icc_self ht), inner_u_be_pi] at h
  obtain ⟨hp, he⟩ := h
  have hb : bval θ f t ((vtxP 𝔇 (be t + π)) 0) ((vtxP 𝔇 (be t + π)) 1) =
      bval θ f t (ED1 θ f (min t ψ)) (ED2 θ f (min t ψ)) := by
    unfold bval; linarith
  rcases le_or_gt t ψ with h' | h'
  · rw [min_eq_left h'] at hb ⊢
    rw [bval_ED_self] at hb
    exact H.face_Dcut_early ht hp hb
  · rw [min_eq_right h'.le] at hb ⊢
    exact H.face_Dcut_mid ⟨h', ht.2⟩ hp hb

/-- `Y_D = v⁻_D(β(χ) + π) = q(χ)`. On the empty gap `ψ = χ` this uses the one-sided derivative
of `s ↦ (Y_D − y(s)) · u_β(s)` at `s = χ`. -/
theorem vtxM_Dcut_chi :
    vtxM 𝔇 (be (θ - φ) + π) = !₂[Q1 θ f (θ - φ), Q2 θ f (θ - φ)] := by
  have hK := H.isCompact_Dcut
  have hq := H.ED_mem_Dcut (x := ψ) ⟨H.hψ0.le, le_rfl⟩
  have hsupp := H.supportFn_Dcut ⟨by linarith [H.hφθ], le_rfl⟩
  rw [min_eq_right H.hψχ] at hsupp
  have hqe : (!₂[ED1 θ f ψ, ED2 θ f ψ] : ℝ²) ∈ edge 𝔇 (be (θ - φ) + π) := by
    rw [mem_edge_iff, hsupp, inner_u_be_pi, mk_zero, mk_one]; exact ⟨hq, rfl⟩
  have h := vtxM_mem_edge hK H.Dcut_nonempty (be (θ - φ) + π)
  have hmin := edgeMin_le_inner_v hK hqe
  rw [← inner_vtxM_v] at hmin
  rw [mem_edge_iff, hsupp, inner_u_be_pi] at h
  obtain ⟨hp, he⟩ := h
  rw [H.qχ_eq_ED]
  set P := vtxM 𝔇 (be (θ - φ) + π)
  set χ := θ - φ with hχ
  rw [inner_v_be_pi, inner_v_be_pi, mk_zero, mk_one] at hmin
  have hpψ := (H.mem_Dcut.1 hp).2 ψ ⟨H.hψ0.le, H.hψχ⟩
  have hEψ := bval_ED_self θ f ψ
  set w0 := P 0 - ED1 θ f ψ
  set w1 := P 1 - ED2 θ f ψ
  have hBχ : -(w0 * sin χ) + w1 * cos χ = 0 := by simp only [w0, w1]; linarith
  have hβ : w0 * cos χ + w1 * sin χ ≤ 0 := by simp only [w0, w1]; linarith
  have hpy := sin_sq_add_cos_sq χ
  set β := w0 * cos χ + w1 * sin χ
  have hw0 : w0 = β * cos χ := by
    simp only [β]; linear_combination -sin χ * hBχ - w0 * hpy
  have hw1 : w1 = β * sin χ := by
    simp only [β]; linear_combination cos χ * hBχ - w1 * hpy
  have hβ0 : β = 0 := by
    refine le_antisymm hβ ?_
    rcases H.hψχ.lt_or_eq with hlt | heq
    · have hBψ : 0 ≤ -(w0 * sin ψ) + w1 * cos ψ := by
        unfold bval at hpψ hEψ; simp only [w0, w1]; linarith
      have hs : 0 < sin (χ - ψ) := sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [H.hπ, H.hφ0, H.hψ0])
      have hdet : -(w0 * sin ψ) + w1 * cos ψ = β * sin (χ - ψ) := by
        have e := sin_sub χ ψ
        rw [hw0, hw1, e]; ring
      rw [hdet] at hBψ
      by_contra hneg
      push Not at hneg
      nlinarith [mul_neg_of_neg_of_pos hneg hs]
    · -- the empty gap: `s ↦ bval s P` has a minimum at the end `s = χ = ψ`
      have heq' : ψ = χ := heq
      have hPD := (H.mem_Dcut.1 hp).2
      rw [← heq'] at hBχ hpy
      have hPψ : bval θ f ψ (P 0) (P 1) = -1 := by
        unfold bval at hEψ ⊢; simp only [w0, w1] at hBχ; linear_combination hBχ + hEψ
      have hd := deriv_nonpos_of_min_right (g := fun s => bval θ f s (P 0) (P 1)) H.hψ0
        (fun s hs => by simp only [hPψ]; exact hPD s ⟨hs.1, by linarith [hs.2]⟩)
        (ArmFacts.hasDerivAt_bval H.hs.ne' H.hf (P 0) (P 1) ψ)
      have key : -f (θ - ψ) - (P 0 - Y1 θ f ψ) * cos ψ - (P 1 - Y2 θ f ψ) * sin ψ = -β := by
        simp only [β, w0, w1, ← heq', ED1, ED2, Cb1, Cb2]
        linear_combination f (θ - ψ) * hpy
      linarith
  have hw0' : w0 = 0 := by rw [hw0, hβ0]; ring
  have hw1' : w1 = 0 := by rw [hw1, hβ0]; ring
  exact eq_mk_of (by linarith) (by linarith)

/-! ## The length measure of the `D`-tail -/

theorem intervalIntegrable_wD (a b : ℝ) : IntervalIntegrable (wD ψ ρ) volume a b :=
  intervalIntegrable_iff.2
    ((intervalIntegrable_const.sub (H.dens.integ a b)).def'.indicator measurableSet_Iio)

/-- The arc-length function of `D` on the tail normals. -/
theorem arcFn_Dcut_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < θ - φ) :
    arcFn 𝔇 (be b + π) - arcFn 𝔇 (be a + π) = ∫ t in a..b, wD ψ ρ t := by
  have hh := continuous_supportFn H.isCompact_Dcut H.Dcut_nonempty
  have hc1 := FiveSofa.continuous_ED1 (θ := θ) H.hf
  have hc2 := FiveSofa.continuous_ED2 (θ := θ) H.hf
  have hm : Continuous fun t : ℝ => min t ψ := continuous_id.min continuous_const
  have hE1 : Continuous fun t => ED1 θ f (min t ψ) := hc1.comp hm
  have hE2 : Continuous fun t => ED2 θ f (min t ψ) := hc2.comp hm
  set G : ℝ → ℝ := fun t => ED1 θ f (min t ψ) * cos t + ED2 θ f (min t ψ) * sin t with hGdef
  set Hs : ℝ → ℝ := fun t =>
    -(-(ED1 θ f (min t ψ) * sin t) + ED2 θ f (min t ψ) * cos t) with hHdef
  have hG : ∀ t ∈ Ioo 0 (θ - φ), ⟪vtxP 𝔇 (be t + π), v (be t + π)⟫ = G t :=
    fun t ht => by rw [H.vtxP_Dcut ht, inner_v_be_pi, mk_zero, mk_one]
  have hHv : ∀ t ∈ Icc 0 (θ - φ), supportFn 𝔇 (be t + π) = Hs t := fun t ht =>
    H.supportFn_Dcut ht
  have hGc : Continuous G := by simp only [hGdef]; fun_prop
  have hHc : Continuous Hs := by simp only [hHdef]; fun_prop
  have hGd : ∀ t ∈ Ioo a b \ (E ∪ {ψ}), HasDerivAt G (wD ψ ρ t - Hs t) t := by
    rintro t ⟨htab, ht⟩
    simp only [mem_union, mem_singleton_iff, not_or] at ht
    have ht0 : t ∈ Ioo 0 θ := ⟨by linarith [htab.1], by linarith [htab.2, H.hφ0]⟩
    rcases lt_or_gt_of_ne ht.2 with h | h
    · have hev : G =ᶠ[𝓝 t] fun s => ED1 θ f s * cos s + ED2 θ f s * sin s := by
        filter_upwards [Iio_mem_nhds h] with s hs
        simp only [hGdef, min_eq_left (mem_Iio.1 hs).le]
      refine ((((H.hasDerivAt_ED1 ht0 ht.1).mul (hasDerivAt_cos t)).add
        ((H.hasDerivAt_ED2 ht0 ht.1).mul (hasDerivAt_sin t))).congr_of_eventuallyEq
          hev).congr_deriv ?_
      simp only [wD, hHdef, min_eq_left h.le]
      rw [indicator_of_mem (show t ∈ Iio ψ from h)]
      linear_combination (1 - ρ t) * sin_sq_add_cos_sq t
    · have hev : G =ᶠ[𝓝 t] fun s => ED1 θ f ψ * cos s + ED2 θ f ψ * sin s := by
        filter_upwards [Ioi_mem_nhds h] with s hs
        simp only [hGdef, min_eq_right (mem_Ioi.1 hs).le]
      refine ((((hasDerivAt_cos t).const_mul _).add ((hasDerivAt_sin t).const_mul _)
        ).congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [wD, hHdef, min_eq_right h.le]
      rw [indicator_of_notMem (show t ∉ Iio ψ from not_lt.2 h.le)]
      ring
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le G (fun t => wD ψ ρ t - Hs t) hab
    (H.dens.countable.union (countable_singleton ψ)) hGc.continuousOn hGd
    ((H.intervalIntegrable_wD a b).sub (hHc.intervalIntegrable a b))
  rw [intervalIntegral.integral_sub (H.intervalIntegrable_wD a b)
    (hHc.intervalIntegrable a b)] at hFTC
  have hint : ∫ s in be a + π..be b + π, supportFn 𝔇 s = ∫ t in a..b, Hs t := by
    rw [show be a + π = a + (π / 2 + π) by simp only [be]; ring,
      show be b + π = b + (π / 2 + π) by simp only [be]; ring,
      ← intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    have e : t + (π / 2 + π) = be t + π := by simp only [be]; ring
    simp only [e]
    exact hHv t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub := intervalIntegral.integral_interval_sub_left
    (hh.intervalIntegrable (μ := volume) 0 (be b + π))
    (hh.intervalIntegrable (μ := volume) 0 (be a + π))
  unfold arcFn
  rw [hG b ⟨ha.trans_le hab, hb⟩, hG a ⟨ha, hab.trans_lt hb⟩]
  linarith

/-- **The length measure of the `D`-tail**: `dσ̆_D = (1 − ρ) 𝟙_{(0, ψ)} dt`. -/
theorem brSigD_Dcut :
    brSigD θ φ 𝔇 = (volume.restrict (Ioo 0 ψ)).withDensity
      (fun t => ENNReal.ofReal (1 - ρ t)) := by
  have hρ : Measurable fun t => 1 - ρ t := measurable_const.sub H.dens.meas
  have h1 : brSigD θ φ 𝔇 = (volume.restrict (Ioo 0 (θ - φ))).withDensity
      (fun t => ENNReal.ofReal (wD ψ ρ t)) := by
    unfold brSigD
    rw [show (fun ψ' : ℝ => ψ' - π - π / 2) = (fun x => x - (π / 2 + π)) from
      funext fun x => by ring]
    refine restrict_Ioo_eq_withDensity_of_Ioc (hρ.indicator measurableSet_Iio)
      (fun a b => (H.intervalIntegrable_wD a b).def'.mono_set Ioc_subset_uIoc)
      (fun t ht => ?_) fun a b ha hab hb => ?_
    · simp only [wD, indicator_apply]
      split_ifs with h
      · linarith [H.le_one t ⟨ht.1, h⟩]
      · exact le_rfl
    · rw [Measure.map_apply (measurable_sub_const _) measurableSet_Ioc, preimage_sub_const_Ioc,
        show a + (π / 2 + π) = be a + π by simp only [be]; ring,
        show b + (π / 2 + π) = be b + π by simp only [be]; ring,
        sigmaK_Ioc H.isCompact_Dcut H.Dcut_nonempty]
      exact congrArg ENNReal.ofReal (H.arcFn_Dcut_sub ha hab.le hb)
  rw [h1, ← withDensity_indicator measurableSet_Ioo, ← withDensity_indicator measurableSet_Ioo]
  congr 1
  funext t
  simp only [wD, indicator_apply, mem_Ioo, mem_Iio]
  have := H.hψχ
  by_cases hA : 0 < t ∧ t < ψ
  · rw [if_pos hA, if_pos (show 0 < t ∧ t < θ - φ from ⟨hA.1, by linarith [hA.2]⟩), if_pos hA.2]
  · rw [if_neg hA]
    by_cases hB : 0 < t ∧ t < θ - φ
    · rw [if_pos hB, if_neg (fun h => hA ⟨hB.1, h⟩), ENNReal.ofReal_zero]
    · rw [if_neg hB]

/-- The length measure of the `D`-tail in terms of the contact density `ρ_β` of the cap. -/
theorem brSigD_eq :
    brSigD θ φ 𝔇 = (volume.restrict (Icc 0 ψ)).withDensity
      (fun t => ENNReal.ofReal (1 - rhoBe 𝒦 t)) := by
  rw [H.brSigD_Dcut, Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine withDensity_congr_ae ?_
  have h := ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Icc le_rfl (by linarith [H.hψχ, H.hφ0]) : Icc 0 ψ ⊆ Icc 0 θ) H.dens.rhoBe_ae
  filter_upwards [h] with t ht
  rw [ht]

/-! ## The `β`-walls -/

theorem wallD_eq {t : ℝ} (ht : t ∈ Icc 0 (θ - φ)) :
    supportFn 𝒦 (be t) + supportFn 𝔇 (be t + π) =
      -bval θ f t (ED1 θ f (min t ψ)) (ED2 θ f (min t ψ)) := by
  have e := bval_eq_inner (θ := θ) (f := f) t (!₂[ED1 θ f (min t ψ), ED2 θ f (min t ψ)] : ℝ²)
  rw [mk_zero, mk_one, inner_u_be, mk_zero, mk_one] at e
  rw [H.A.supportFn_K_be ⟨ht.1, by linarith [ht.2, H.hφ0]⟩, H.supportFn_Dcut ht]
  linarith

theorem wallD {t : ℝ} (ht : t ∈ Icc 0 (θ - φ)) :
    supportFn 𝒦 (be t) + supportFn 𝔇 (be t + π) ≤ 1 := by
  rw [H.wallD_eq ht]
  linarith [H.clear t ht (min t ψ) ⟨le_min ht.1 H.hψ0.le, min_le_right _ _⟩]

theorem contactD {t : ℝ} (ht : t ∈ Icc 0 ψ) :
    supportFn 𝒦 (be t) + supportFn 𝔇 (be t + π) = 1 := by
  rw [H.wallD_eq ⟨ht.1, ht.2.trans H.hψχ⟩, min_eq_left ht.2, bval_ED_self]; norm_num

theorem wallD_right : supportFn 𝒦 (be (θ - φ)) + supportFn 𝔇 (be (θ - φ) + π) = 1 := by
  rw [H.wallD_eq ⟨by linarith [H.hφθ], le_rfl⟩, min_eq_right H.hψχ, H.join1, H.join2,
    bval_Q_self]; norm_num

/-! ## The `B`-tail by reflection: `E_B(x) = σ(E_D(θ − x))` -/

theorem EB1_eq (x : ℝ) : EB1 θ f x = Mid θ f - ED1 θ f (θ - x) := by
  have h := FiveSofa.ED1_eq (θ := θ) H.hf (θ - x)
  rw [sub_sub_cancel] at h
  linarith

theorem EB2_eq (x : ℝ) : EB2 θ f x = ED2 θ f (θ - x) := by
  rw [FiveSofa.ED2_eq H.hf, sub_sub_cancel]

theorem memB {x : ℝ} (hx : x ∈ Icc (θ - ψ) θ) : InCap θ f (EB1 θ f x) (EB2 θ f x) := by
  have h := inCap_reflect H.hf (H.mem (θ - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  rwa [← H.EB1_eq, ← H.EB2_eq] at h

theorem clearB {t : ℝ} (ht : t ∈ Icc φ θ) {x : ℝ} (hx : x ∈ Icc (θ - ψ) θ) :
    -1 ≤ aval θ f t (EB1 θ f x) (EB2 θ f x) := by
  rw [FiveSofa.aval_eq_bval H.hf, H.EB1_eq, H.EB2_eq, sub_sub_cancel]
  exact H.clear _ ⟨by linarith [ht.2], by linarith [ht.1]⟩ _
    ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem joinB1 : Q1 θ f φ = EB1 θ f (θ - ψ) := by
  have h := FiveSofa.Q1_sub H.hs.ne' H.hf φ
  rw [H.EB1_eq, sub_sub_cancel, H.join1, h]; ring

theorem joinB2 : Q2 θ f φ = EB2 θ f (θ - ψ) := by
  rw [H.EB2_eq, sub_sub_cancel, H.join2, FiveSofa.Q2_sub H.hs.ne' H.hf]

/-- The exceptional set of the `B`-tail. -/
theorem countableB : ((fun x => θ - x) ⁻¹' E).Countable :=
  H.dens.countable.preimage sub_right_injective

theorem hasDerivAt_EB1 {x : ℝ} (hx : x ∈ Ioo (θ - ψ) θ) (hE : x ∉ (fun x => θ - x) ⁻¹' E) :
    HasDerivAt (EB1 θ f) ((1 - ρ (θ - x)) * cos (θ - x)) x := by
  have h0 : θ - x ∈ Ioo 0 θ := ⟨by linarith [hx.2], by linarith [hx.1, H.hψχ, H.hφ0]⟩
  have e : EB1 θ f = fun x => Mid θ f - ED1 θ f (θ - x) := funext H.EB1_eq
  rw [e]
  exact (((H.hasDerivAt_ED1 h0 hE).comp_const_sub θ x).const_sub _).congr_deriv (by ring)

theorem hasDerivAt_EB2 {x : ℝ} (hx : x ∈ Ioo (θ - ψ) θ) (hE : x ∉ (fun x => θ - x) ⁻¹' E) :
    HasDerivAt (EB2 θ f) ((ρ (θ - x) - 1) * sin (θ - x)) x := by
  have h0 : θ - x ∈ Ioo 0 θ := ⟨by linarith [hx.2], by linarith [hx.1, H.hψχ, H.hφ0]⟩
  have e : EB2 θ f = fun x => ED2 θ f (θ - x) := funext H.EB2_eq
  rw [e]
  exact ((H.hasDerivAt_ED2 h0 hE).comp_const_sub θ x).congr_deriv (by ring)

/-! ## The body `B_K` -/

theorem mem_Bcut {p : ℝ²} :
    p ∈ 𝔅 ↔ InCap θ f (p 0) (p 1) ∧ ∀ t ∈ Icc φ θ, -1 ≤ aval θ f t (p 0) (p 1) := by
  simp only [Bcut, mem_inter_iff, mem_iInter₂, hpB, mem_ofPred_eq]
  rw [H.A.mem_K_iff]
  refine and_congr_right fun _ => forall₂_congr fun t ht => ?_
  rw [H.A.supportFn_K_al ⟨by linarith [ht.1, H.hφ0], ht.2⟩, aval_eq_inner]
  constructor <;> intro h <;> linarith

theorem isCompact_Bcut : IsCompact 𝔅 :=
  H.A.isCompact_K.inter_right (isClosed_biInter fun _ _ =>
    isClosed_le continuous_const (continuous_id.inner continuous_const))

theorem convex_Bcut : Convex ℝ 𝔅 := by
  refine (convex_capOf θ _).inter (convex_iInter₂ fun t _ => ?_)
  intro x hx y hy a b ha hb hab
  simp only [hpB, mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  have hc : supportFn 𝒦 (al θ t) - 1 =
      a * (supportFn 𝒦 (al θ t) - 1) + b * (supportFn 𝒦 (al θ t) - 1) :=
    by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem EB_mem_Bcut {x : ℝ} (hx : x ∈ Icc (θ - ψ) θ) : (!₂[EB1 θ f x, EB2 θ f x] : ℝ²) ∈ 𝔅 := by
  rw [H.mem_Bcut, mk_zero, mk_one]
  exact ⟨H.memB hx, fun t ht => H.clearB ht hx⟩

theorem Bcut_nonempty : (𝔅).Nonempty :=
  ⟨_, H.EB_mem_Bcut ⟨by linarith [H.hψ0], le_rfl⟩⟩

theorem qφ_eq_EB : (!₂[Q1 θ f φ, Q2 θ f φ] : ℝ²) = !₂[EB1 θ f (θ - ψ), EB2 θ f (θ - ψ)] := by
  rw [H.joinB1, H.joinB2]

theorem φ_le_T : φ ≤ θ - ψ := by linarith [H.hψχ]

/-- `−u_{α(t)}` supports `B` at `E_B(max(t, θ − ψ))` for `t ∈ [φ, θ]`. -/
theorem aval_PB_le {t : ℝ} (ht : t ∈ Icc φ θ) {p : ℝ²} (hp : p ∈ 𝔅) :
    aval θ f t (EB1 θ f (max t (θ - ψ))) (EB2 θ f (max t (θ - ψ))) ≤
      aval θ f t (p 0) (p 1) := by
  have hpB := (H.mem_Bcut.1 hp).2
  rcases le_total (θ - ψ) t with h | h
  · rw [max_eq_left h, aval_EB_self]; exact hpB t ht
  rw [max_eq_right h]
  set T := θ - ψ
  have hTθ : T ≤ θ := by linarith [H.hψ0]
  set w0 := p 0 - EB1 θ f T
  set w1 := p 1 - EB2 θ f T
  have hA : ∀ r, aval θ f r (p 0) (p 1) - aval θ f r (EB1 θ f T) (EB2 θ f T) =
      w0 * sin (θ - r) + w1 * cos (θ - r) := fun r => by simp only [aval, w0, w1]; ring
  have hAφ : 0 ≤ w0 * sin (θ - φ) + w1 * cos (θ - φ) := by
    rw [← hA, ← H.joinB1, ← H.joinB2, aval_Q_self H.hs.ne']
    linarith [hpB φ ⟨le_rfl, H.hφθ.le⟩]
  have hAT : 0 ≤ w0 * sin (θ - T) + w1 * cos (θ - T) := by
    rw [← hA, aval_EB_self]
    linarith [hpB T ⟨H.φ_le_T, hTθ⟩]
  have hc := sinusoid_comb w0 w1 θ φ t T
  rcases h.lt_or_eq with h' | h'
  · have h1 : 0 < sin (T - φ) := sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
      (by linarith [H.hπ, H.hφ0, H.hψ0])
    have h2 : 0 ≤ sin (T - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [H.hπ, ht.1, H.hφ0, H.hψ0])
    have h3 : 0 ≤ sin (t - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
      (by linarith [H.hπ, H.hφ0, H.hψ0, ht.2])
    have : 0 ≤ w0 * sin (θ - t) + w1 * cos (θ - t) := by
      by_contra hneg
      push Not at hneg
      nlinarith [mul_nonneg h2 hAφ, mul_nonneg h3 hAT, mul_pos h1 (neg_pos.2 hneg)]
    linarith [hA t]
  · rw [h']; linarith [hA T]

/-- The support value of `B` on the normals `−u_{α(t)}`, `t ∈ [φ, θ]`. -/
theorem supportFn_Bcut {t : ℝ} (ht : t ∈ Icc φ θ) :
    supportFn 𝔅 (al θ t + π) =
      -(EB1 θ f (max t (θ - ψ)) * sin (θ - t) + EB2 θ f (max t (θ - ψ)) * cos (θ - t)) := by
  have hP := H.EB_mem_Bcut (x := max t (θ - ψ))
    ⟨le_max_right _ _, max_le ht.2 (by linarith [H.hψ0])⟩
  rw [supportFn_eq_of_max hP, inner_u_al_pi, mk_zero, mk_one]
  intro p hp
  have := H.aval_PB_le ht hp
  rw [inner_u_al_pi, inner_u_al_pi, mk_zero, mk_one]
  unfold aval at this
  linarith

/-- The envelope argument on the `B`-tail: if `p ∈ B` is on the wall at time `t ∈ (φ, θ)`, then
`p = E_B(t)`. -/
theorem face_Bcut_late {t : ℝ} (ht : t ∈ Ioo φ θ) {p : ℝ²} (hp : p ∈ 𝔅)
    (hpt : aval θ f t (p 0) (p 1) = -1) : p = !₂[EB1 θ f t, EB2 θ f t] := by
  set x := p 0
  set y := p 1
  have hpB := (H.mem_Bcut.1 hp).2
  have hle : ∀ s ∈ Icc φ θ, (fun s => -aval θ f s x y) s ≤ (fun s => -aval θ f s x y) t :=
    fun s hs => by simp only [hpt]; linarith [hpB s hs]
  have hD0 := FiveSofa.RA.deriv_eq_zero_of_max_Icc ht hle
    (ArmFacts.hasDerivAt_aval H.hs.ne' H.hf x y t).neg
  have hD : f t - (x - Y1 θ f t) * cos (θ - t) + (y - Y2 θ f t) * sin (θ - t) = 0 :=
    neg_eq_zero.1 hD0
  have hpy := sin_sq_add_cos_sq (θ - t)
  unfold aval at hpt
  refine eq_mk_of ?_ ?_
  · simp only [EB1, Ca1]
    linear_combination sin (θ - t) * hpt - cos (θ - t) * hD - (x - Y1 θ f t) * hpy
  · simp only [EB2, Ca2]
    linear_combination cos (θ - t) * hpt + sin (θ - t) * hD - (y - Y2 θ f t) * hpy

/-- The corner: the face of `B` on the normal `−u_{α(t)}`, `t ∈ (φ, θ − ψ)`, is `{q(φ)}`. -/
theorem face_Bcut_mid {t : ℝ} (ht : t ∈ Ioo φ (θ - ψ)) {p : ℝ²} (hp : p ∈ 𝔅)
    (hpt : aval θ f t (p 0) (p 1) = aval θ f t (EB1 θ f (θ - ψ)) (EB2 θ f (θ - ψ))) :
    p = !₂[EB1 θ f (θ - ψ), EB2 θ f (θ - ψ)] := by
  have hpB := (H.mem_Bcut.1 hp).2
  set T := θ - ψ
  have hTθ : T ≤ θ := by linarith [H.hψ0]
  set w0 := p 0 - EB1 θ f T
  set w1 := p 1 - EB2 θ f T
  have hA : ∀ r, aval θ f r (p 0) (p 1) - aval θ f r (EB1 θ f T) (EB2 θ f T) =
      w0 * sin (θ - r) + w1 * cos (θ - r) := fun r => by simp only [aval, w0, w1]; ring
  have hAφ : 0 ≤ w0 * sin (θ - φ) + w1 * cos (θ - φ) := by
    rw [← hA, ← H.joinB1, ← H.joinB2, aval_Q_self H.hs.ne']
    linarith [hpB φ ⟨le_rfl, H.hφθ.le⟩]
  have hAT : 0 ≤ w0 * sin (θ - T) + w1 * cos (θ - T) := by
    rw [← hA, aval_EB_self]
    linarith [hpB T ⟨H.φ_le_T, hTθ⟩]
  have hAt : w0 * sin (θ - t) + w1 * cos (θ - t) = 0 := by rw [← hA]; linarith
  have hc := sinusoid_comb w0 w1 θ φ t T
  have h1 : 0 < sin (T - φ) := sin_pos_of_pos_of_lt_pi (by linarith [ht.1, ht.2])
    (by linarith [H.hπ, H.hφ0, H.hψ0])
  have h2 : 0 < sin (T - t) := sin_pos_of_pos_of_lt_pi (by linarith [ht.2])
    (by linarith [H.hπ, ht.1, H.hφ0, H.hψ0])
  have h3 : 0 < sin (t - φ) := sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
    (by linarith [H.hπ, ht.2, H.hφ0, H.hψ0])
  rw [hAt, mul_zero] at hc
  have e1 : w0 * sin (θ - φ) + w1 * cos (θ - φ) = 0 := by
    nlinarith [mul_nonneg h2.le hAφ, mul_nonneg h3.le hAT]
  have e2 : w0 * sin (θ - T) + w1 * cos (θ - T) = 0 := by
    nlinarith [mul_nonneg h2.le hAφ, mul_nonneg h3.le hAT]
  have hdet : sin (T - φ) = sin (θ - φ) * cos (θ - T) - cos (θ - φ) * sin (θ - T) := by
    rw [← sin_sub]; ring_nf
  have hw0 : w0 * sin (T - φ) = 0 := by
    rw [hdet]; linear_combination cos (θ - T) * e1 - cos (θ - φ) * e2
  have hw1 : w1 * sin (T - φ) = 0 := by
    rw [hdet]; linear_combination -sin (θ - T) * e1 + sin (θ - φ) * e2
  have hw0' : w0 = 0 := (mul_eq_zero.1 hw0).resolve_right h1.ne'
  have hw1' : w1 = 0 := (mul_eq_zero.1 hw1).resolve_right h1.ne'
  exact eq_mk_of (by linarith) (by linarith)

/-- `v⁺_B(α(t) + π) = E_B(max(t, θ − ψ))` for `t ∈ (φ, θ)`. -/
theorem vtxP_Bcut {t : ℝ} (ht : t ∈ Ioo φ θ) :
    vtxP 𝔅 (al θ t + π) = !₂[EB1 θ f (max t (θ - ψ)), EB2 θ f (max t (θ - ψ))] := by
  have h := vtxP_mem_edge H.isCompact_Bcut H.Bcut_nonempty (al θ t + π)
  rw [mem_edge_iff, H.supportFn_Bcut (Ioo_subset_Icc_self ht), inner_u_al_pi] at h
  obtain ⟨hp, he⟩ := h
  have ha : aval θ f t ((vtxP 𝔅 (al θ t + π)) 0) ((vtxP 𝔅 (al θ t + π)) 1) =
      aval θ f t (EB1 θ f (max t (θ - ψ))) (EB2 θ f (max t (θ - ψ))) := by
    unfold aval; linarith
  rcases le_or_gt (θ - ψ) t with h' | h'
  · rw [max_eq_left h'] at ha ⊢
    rw [aval_EB_self] at ha
    exact H.face_Bcut_late ht hp ha
  · rw [max_eq_right h'.le] at ha ⊢
    exact H.face_Bcut_mid ⟨ht.1, h'⟩ hp ha

/-- `Y_B = v⁺_B(α(φ) + π) = q(φ)`. On the empty gap `θ − ψ = φ` this uses the one-sided
derivative of `s ↦ (Y_B − y(s)) · u_α(s)` at `s = φ`. -/
theorem vtxP_Bcut_phi :
    vtxP 𝔅 (al θ φ + π) = !₂[Q1 θ f φ, Q2 θ f φ] := by
  have hK := H.isCompact_Bcut
  have hTθ : θ - ψ ≤ θ := by linarith [H.hψ0]
  have hq := H.EB_mem_Bcut (x := θ - ψ) ⟨le_rfl, hTθ⟩
  have hsupp := H.supportFn_Bcut ⟨le_rfl, H.hφθ.le⟩
  rw [max_eq_right H.φ_le_T] at hsupp
  have hqe : (!₂[EB1 θ f (θ - ψ), EB2 θ f (θ - ψ)] : ℝ²) ∈ edge 𝔅 (al θ φ + π) := by
    rw [mem_edge_iff, hsupp, inner_u_al_pi, mk_zero, mk_one]; exact ⟨hq, rfl⟩
  have h := vtxP_mem_edge hK H.Bcut_nonempty (al θ φ + π)
  have hmax := inner_v_le_edgeMax hK hqe
  rw [← inner_vtxP_v] at hmax
  rw [mem_edge_iff, hsupp, inner_u_al_pi] at h
  obtain ⟨hp, he⟩ := h
  rw [H.qφ_eq_EB]
  set P := vtxP 𝔅 (al θ φ + π)
  set T := θ - ψ with hT
  rw [inner_v_al_pi, inner_v_al_pi, mk_zero, mk_one] at hmax
  have hpT := (H.mem_Bcut.1 hp).2 T ⟨H.φ_le_T, hTθ⟩
  have hET := aval_EB_self θ f T
  set w0 := P 0 - EB1 θ f T
  set w1 := P 1 - EB2 θ f T
  have hα : w0 * sin (θ - φ) + w1 * cos (θ - φ) = 0 := by simp only [w0, w1]; linarith
  have hβ : -(w0 * cos (θ - φ)) + w1 * sin (θ - φ) ≤ 0 := by simp only [w0, w1]; linarith
  have hpy := sin_sq_add_cos_sq (θ - φ)
  set β := -(w0 * cos (θ - φ)) + w1 * sin (θ - φ)
  have hw0 : w0 = -(β * cos (θ - φ)) := by
    simp only [β]; linear_combination sin (θ - φ) * hα - w0 * hpy
  have hw1 : w1 = β * sin (θ - φ) := by
    simp only [β]; linear_combination cos (θ - φ) * hα - w1 * hpy
  have hβ0 : β = 0 := by
    refine le_antisymm hβ ?_
    rcases H.φ_le_T.lt_or_eq with hlt | heq
    · have hTT : 0 ≤ w0 * sin (θ - T) + w1 * cos (θ - T) := by
        unfold aval at hpT hET; simp only [w0, w1]; linarith
      have hs : 0 < sin (T - φ) := sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [H.hπ, H.hφ0, H.hψ0])
      have hdet : w0 * sin (θ - T) + w1 * cos (θ - T) = β * sin (T - φ) := by
        have e : sin (T - φ) = sin (θ - φ) * cos (θ - T) - cos (θ - φ) * sin (θ - T) := by
          rw [← sin_sub]; ring_nf
        rw [hw0, hw1, e]; ring
      rw [hdet] at hTT
      by_contra hneg
      push Not at hneg
      nlinarith [mul_neg_of_neg_of_pos hneg hs]
    · -- the empty gap: `s ↦ aval s P` has a minimum at the end `s = φ = θ − ψ`
      have heq' : T = φ := heq.symm
      have hPB := (H.mem_Bcut.1 hp).2
      have hPφ : aval θ f φ (P 0) (P 1) = -1 := by
        rw [heq'] at hET
        unfold aval at hET ⊢; simp only [w0, w1, heq'] at hα; linear_combination hα + hET
      have hd := deriv_nonneg_of_min_left (g := fun s => aval θ f s (P 0) (P 1)) H.hφθ
        (fun s hs => by simp only [hPφ]; exact hPB s hs)
        (ArmFacts.hasDerivAt_aval H.hs.ne' H.hf (P 0) (P 1) φ)
      have key : f φ - (P 0 - Y1 θ f φ) * cos (θ - φ) + (P 1 - Y2 θ f φ) * sin (θ - φ) = β := by
        simp only [β, w0, w1, heq', EB1, EB2, Ca1, Ca2]
        linear_combination (-f φ) * hpy
      linarith
  have hw0' : w0 = 0 := by rw [hw0, hβ0]; ring
  have hw1' : w1 = 0 := by rw [hw1, hβ0]; ring
  exact eq_mk_of (by linarith) (by linarith)

/-! ## The length measure of the `B`-tail -/

theorem intervalIntegrable_rho_sub (a b : ℝ) :
    IntervalIntegrable (fun t => ρ (θ - t)) volume a b := by
  have h := (H.dens.integ (θ - a) (θ - b)).comp_sub_left θ
  simpa only [sub_sub_cancel] using h

theorem intervalIntegrable_wB (a b : ℝ) : IntervalIntegrable (wB θ ψ ρ) volume a b :=
  intervalIntegrable_iff.2
    ((intervalIntegrable_const.sub (H.intervalIntegrable_rho_sub a b)).def'.indicator
      measurableSet_Ioi)

/-- The arc-length function of `B` on the tail normals. -/
theorem arcFn_Bcut_sub {a b : ℝ} (ha : φ < a) (hab : a ≤ b) (hb : b < θ) :
    arcFn 𝔅 (al θ b + π) - arcFn 𝔅 (al θ a + π) = ∫ t in a..b, wB θ ψ ρ t := by
  have hh := continuous_supportFn H.isCompact_Bcut H.Bcut_nonempty
  set T := θ - ψ with hTdef
  have hc1 := FiveSofa.continuous_EB1 (θ := θ) H.hf
  have hc2 := FiveSofa.continuous_EB2 (θ := θ) H.hf
  have hm : Continuous fun t : ℝ => max t T := continuous_id.max continuous_const
  have hE1 : Continuous fun t => EB1 θ f (max t T) := hc1.comp hm
  have hE2 : Continuous fun t => EB2 θ f (max t T) := hc2.comp hm
  set G : ℝ → ℝ := fun t => EB1 θ f (max t T) * cos (θ - t) - EB2 θ f (max t T) * sin (θ - t)
    with hGdef
  set Hs : ℝ → ℝ := fun t =>
    -(EB1 θ f (max t T) * sin (θ - t) + EB2 θ f (max t T) * cos (θ - t)) with hHdef
  have hG : ∀ t ∈ Ioo φ θ, ⟪vtxP 𝔅 (al θ t + π), v (al θ t + π)⟫ = G t :=
    fun t ht => by rw [H.vtxP_Bcut ht, inner_v_al_pi, mk_zero, mk_one]
  have hHv : ∀ t ∈ Icc φ θ, supportFn 𝔅 (al θ t + π) = Hs t := fun t ht => H.supportFn_Bcut ht
  have hGc : Continuous G := by simp only [hGdef]; fun_prop
  have hHc : Continuous Hs := by simp only [hHdef]; fun_prop
  have hsn : ∀ t, HasDerivAt (fun s => sin (θ - s)) (cos (θ - t) * (-1)) t := fun t =>
    ((hasDerivAt_id t).const_sub θ).sin
  have hcs : ∀ t, HasDerivAt (fun s => cos (θ - s)) (-sin (θ - t) * (-1)) t := fun t =>
    ((hasDerivAt_id t).const_sub θ).cos
  have hGd : ∀ t ∈ Ioo a b \ ((fun x => θ - x) ⁻¹' E ∪ {T}),
      HasDerivAt G (wB θ ψ ρ t - Hs t) t := by
    rintro t ⟨htab, ht⟩
    simp only [mem_union, mem_singleton_iff, not_or] at ht
    rcases lt_or_gt_of_ne ht.2 with h | h
    · have hev : G =ᶠ[𝓝 t] fun s => EB1 θ f T * cos (θ - s) - EB2 θ f T * sin (θ - s) := by
        filter_upwards [Iio_mem_nhds h] with s hs
        simp only [hGdef, max_eq_right (mem_Iio.1 hs).le]
      refine ((((hcs t).const_mul _).sub ((hsn t).const_mul _)).congr_of_eventuallyEq
        hev).congr_deriv ?_
      simp only [wB, hHdef, max_eq_right h.le]
      rw [indicator_of_notMem (show t ∉ Ioi (θ - ψ) from not_lt.2 h.le)]
      ring
    · have htT : t ∈ Ioo (θ - ψ) θ := ⟨h, by linarith [htab.2]⟩
      have hev : G =ᶠ[𝓝 t] fun s => EB1 θ f s * cos (θ - s) - EB2 θ f s * sin (θ - s) := by
        filter_upwards [Ioi_mem_nhds h] with s hs
        simp only [hGdef, max_eq_left (mem_Ioi.1 hs).le]
      refine ((((H.hasDerivAt_EB1 htT ht.1).mul (hcs t)).sub
        ((H.hasDerivAt_EB2 htT ht.1).mul (hsn t))).congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [wB, hHdef, max_eq_left h.le]
      rw [indicator_of_mem (show t ∈ Ioi (θ - ψ) from h)]
      linear_combination (1 - ρ (θ - t)) * sin_sq_add_cos_sq (θ - t)
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le G (fun t => wB θ ψ ρ t - Hs t) hab
    (H.countableB.union (countable_singleton T)) hGc.continuousOn hGd
    ((H.intervalIntegrable_wB a b).sub (hHc.intervalIntegrable a b))
  rw [intervalIntegral.integral_sub (H.intervalIntegrable_wB a b)
    (hHc.intervalIntegrable a b)] at hFTC
  have hint : ∫ s in al θ a + π..al θ b + π, supportFn 𝔅 s = ∫ t in a..b, Hs t := by
    rw [show al θ a + π = a + (π / 2 - θ + π) by simp only [al]; ring,
      show al θ b + π = b + (π / 2 - θ + π) by simp only [al]; ring,
      ← intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    have e : t + (π / 2 - θ + π) = al θ t + π := by simp only [al]; ring
    simp only [e]
    exact hHv t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub := intervalIntegral.integral_interval_sub_left
    (hh.intervalIntegrable (μ := volume) 0 (al θ b + π))
    (hh.intervalIntegrable (μ := volume) 0 (al θ a + π))
  unfold arcFn
  rw [hG b ⟨ha.trans_le hab, hb⟩, hG a ⟨ha, hab.trans_lt hb⟩]
  linarith

/-- **The length measure of the `B`-tail**: `dσ̆_B = (1 − ρ(θ − t)) 𝟙_{(θ−ψ, θ)} dt`. -/
theorem brSigB_Bcut :
    brSigB θ φ 𝔅 = (volume.restrict (Ioo (θ - ψ) θ)).withDensity
      (fun t => ENNReal.ofReal (1 - ρ (θ - t))) := by
  have hρ : Measurable fun t => 1 - ρ (θ - t) :=
    measurable_const.sub (H.dens.meas.comp (measurable_const.sub measurable_id))
  have h1 : brSigB θ φ 𝔅 = (volume.restrict (Ioo φ θ)).withDensity
      (fun t => ENNReal.ofReal (wB θ ψ ρ t)) := by
    unfold brSigB
    rw [show (fun ψ' : ℝ => ψ' - π - (π / 2 - θ)) = (fun x => x - (π / 2 - θ + π)) from
      funext fun x => by ring]
    refine restrict_Ioo_eq_withDensity_of_Ioc (hρ.indicator measurableSet_Ioi)
      (fun a b => (H.intervalIntegrable_wB a b).def'.mono_set Ioc_subset_uIoc)
      (fun t ht => ?_) fun a b ha hab hb => ?_
    · simp only [wB, indicator_apply]
      split_ifs with h
      · linarith [H.le_one (θ - t) ⟨by linarith [ht.2], by linarith [mem_Ioi.1 h]⟩]
      · exact le_rfl
    · rw [Measure.map_apply (measurable_sub_const _) measurableSet_Ioc, preimage_sub_const_Ioc,
        show a + (π / 2 - θ + π) = al θ a + π by simp only [al]; ring,
        show b + (π / 2 - θ + π) = al θ b + π by simp only [al]; ring,
        sigmaK_Ioc H.isCompact_Bcut H.Bcut_nonempty]
      exact congrArg ENNReal.ofReal (H.arcFn_Bcut_sub ha hab.le hb)
  rw [h1, ← withDensity_indicator measurableSet_Ioo, ← withDensity_indicator measurableSet_Ioo]
  congr 1
  funext t
  simp only [wB, indicator_apply, mem_Ioo, mem_Ioi]
  have := H.φ_le_T
  by_cases hA : θ - ψ < t ∧ t < θ
  · rw [if_pos hA, if_pos (show φ < t ∧ t < θ from ⟨by linarith [hA.1], hA.2⟩), if_pos hA.1]
  · rw [if_neg hA]
    by_cases hB : φ < t ∧ t < θ
    · rw [if_pos hB, if_neg (fun h => hA ⟨h, hB.2⟩), ENNReal.ofReal_zero]
    · rw [if_neg hB]

/-- The length measure of the `B`-tail in terms of the contact density `ρ_α` of the cap. -/
theorem brSigB_eq :
    brSigB θ φ 𝔅 = (volume.restrict (Icc (θ - ψ) θ)).withDensity
      (fun t => ENNReal.ofReal (1 - rhoAl θ 𝒦 t)) := by
  rw [H.brSigB_Bcut, Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine withDensity_congr_ae ?_
  have h := ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Icc (by linarith [H.hψχ, H.hφ0]) le_rfl : Icc (θ - ψ) θ ⊆ Icc 0 θ)
    H.dens.rhoAl_ae
  filter_upwards [h] with t ht
  rw [ht]

/-! ## The `α`-walls -/

theorem wallB_eq {t : ℝ} (ht : t ∈ Icc φ θ) :
    supportFn 𝒦 (al θ t) + supportFn 𝔅 (al θ t + π) =
      -aval θ f t (EB1 θ f (max t (θ - ψ))) (EB2 θ f (max t (θ - ψ))) := by
  have e := aval_eq_inner (θ := θ) (f := f) t
    (!₂[EB1 θ f (max t (θ - ψ)), EB2 θ f (max t (θ - ψ))] : ℝ²)
  rw [mk_zero, mk_one, inner_u_al, mk_zero, mk_one] at e
  rw [H.A.supportFn_K_al ⟨by linarith [ht.1, H.hφ0], ht.2⟩, H.supportFn_Bcut ht]
  linarith

theorem wallB {t : ℝ} (ht : t ∈ Icc φ θ) :
    supportFn 𝒦 (al θ t) + supportFn 𝔅 (al θ t + π) ≤ 1 := by
  rw [H.wallB_eq ht]
  linarith [H.clearB ht (x := max t (θ - ψ))
    ⟨le_max_right _ _, max_le ht.2 (by linarith [H.hψ0])⟩]

theorem contactB {t : ℝ} (ht : t ∈ Icc (θ - ψ) θ) :
    supportFn 𝒦 (al θ t) + supportFn 𝔅 (al θ t + π) = 1 := by
  rw [H.wallB_eq ⟨H.φ_le_T.trans ht.1, ht.2⟩, max_eq_left ht.1, aval_EB_self]; norm_num

theorem wallB_left : supportFn 𝒦 (al θ φ) + supportFn 𝔅 (al θ φ + π) = 1 := by
  rw [H.wallB_eq ⟨le_rfl, H.hφθ.le⟩, max_eq_right H.φ_le_T, ← H.joinB1, ← H.joinB2,
    aval_Q_self H.hs.ne']; norm_num

theorem wallB_right : supportFn 𝒦 (al θ θ) + supportFn 𝔅 (al θ θ + π) = 1 :=
  H.contactB ⟨by linarith [H.hψ0], le_rfl⟩

theorem wallD_left : supportFn 𝒦 (be 0) + supportFn 𝔇 (be 0 + π) = 1 :=
  H.contactD ⟨le_rfl, H.hψ0.le⟩

/-- The triple `(K, B_K, D_K)` lies in `L_θ(φ, θ − φ)` (Definition 19.2.1). -/
theorem inTriples : InTriplesI θ φ (θ - φ) 𝒦 𝔅 𝔇 where
  cap := H.A.isCap
  grounded := H.A.grounded
  body_B := ⟨H.convex_Bcut, H.isCompact_Bcut, H.Bcut_nonempty⟩
  body_D := ⟨H.convex_Dcut, H.isCompact_Dcut, H.Dcut_nonempty⟩
  B_sub := inter_subset_left
  D_sub := inter_subset_left
  wallB _ ht := H.wallB ht
  wallB_left := H.wallB_left
  wallB_right := H.wallB_right
  wallD _ ht := H.wallD ht
  wallD_left := H.wallD_left
  wallD_right := H.wallD_right

/-- **`RefTails`** for a sofa `G_θ = sofaOfArm θ f` whose datum `(φ_G, ψ_G)` is `(φ, ψ)`, from the
tail hypotheses. -/
theorem refTails (hG : Gobtuse θ = sofaOfArm θ f) (hφ : phiG θ = φ) (hψ : psiG θ = ψ) :
    RefTails θ := by
  have hK : Kstar θ = 𝒦 := by rw [Kstar, hG]
  have hφθ := H.hφθ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Bstar, Dstar]; rw [hK, hφ]; exact H.inTriples
  · simp only [Bstar]; rw [hK, hφ, H.vtxP_Bcut_phi, H.A.innerC_K ⟨H.hφ0, hφθ.le⟩]
  · simp only [Dstar]
    rw [hK, hφ, H.vtxM_Dcut_chi, H.A.innerC_K ⟨by linarith, by linarith [H.hφ0]⟩]
  · simp only [Bstar, Dstar]; rw [hK, hφ, hψ]
    refine ⟨?_, ?_, fun t ht => ?_, fun t ht => ?_⟩ <;> simp only [hK, hφ]
    · exact H.brSigB_eq
    · exact H.brSigD_eq
    · exact H.contactB ht
    · exact H.contactD ht

end TailD

end AngledSofa.Obtuse.PatternI
