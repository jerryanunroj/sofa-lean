import SofaProof.FiveSofa.SliceAssembly
import SofaProof.Acute.Setup

/-!
# Lemma 8.5.5 (The region swept by the wedges)

Let `0 < θ < π` and let `q : [0, θ] → ℝ²` be a continuous path starting and ending on the floor,
whose height rises strictly to `H > 0` and then falls strictly. Let `Σ` be a simple arc between
two distinct floor points whose height also rises strictly to `H` and then falls strictly.
Suppose that `Σ` misses every open wedge `W(t)` with apex `q(t)`, and that each point of `Σ` at
height strictly between `0` and `H` lies on the boundary of some `W(t)`, `0 < t < θ`. **Lemma
8.5.5** says that the union of the `W(t)` over `0 < t < θ` meets the closed upper half-plane in
the interior of the curve formed by `Σ` and its base, together with the open base.

Here the wedge with apex `q(t)` is `W(t) = {p | (p − q(t)) · u_α(t) < 0, (p − q(t)) · u_β(t) < 0}`
(`lemma855W`); for `q = q_K` this is the wedge `W_K(t)` of Definition 2.4.1. The arc `Σ` is the
image of a continuous injective `γ : [0, 1] → ℝ²` whose height rises strictly on `[0, μ]` and
falls strictly on `[μ, 1]`.

This file proves the lemma for an arbitrary such path and arc (`lemma855`), with the intermediate
steps of the printed proof:

* `lemma855_slice_iff`: the slice of `W(t)` at height `y` is `(L_t(y), R_t(y))`, of positive
  width `(q₂(t) − y) sin θ / (sin t sin (θ − t))` below the apex (`lemma855_R_sub_L`);
* `lemma855_isPreconnected_slice`, `lemma855_isOpen_slice`: the union `I_y` of the slices is an
  open interval; `lemma855_slice_eq_empty`: no wedge reaches height `H`;
* `lemma855_frontier_mem_closure`: a point of the boundary of `W(t)` below height `H` lies in the
  closure of its slice (at an apex, by limits from nearby times with higher apices);
* `lemma855_infDist_le`: `I_y ⊆ I_0 + [−Cy, Cy]` with `C = max(0, −cot θ)`;
* `lemma855_slice_eq`: for `0 ≤ y < H`, `I_y` is exactly the open interval between the two
  points of `Σ` at height `y`.

**Form of the conclusion.** The printed conclusion names "the interior of the curve formed by
`Σ` and its base". We state the region explicitly, height by height: it is the set of points
`p` with `0 ≤ p₂ < H` lying strictly between the two points of `Σ` at height `p₂` (at `p₂ = 0`
these are the ends of the base, so this is the open base). This is the interior of that Jordan
curve together with the open base; that identification (a Jordan curve statement for a curve
whose horizontal sections are two points) is not formalized here. The hypothesis that `Σ`
misses the wedges is used only for `0 < t < θ`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Filter Metric Sofa
open scoped RealInnerProductSpace Topology

-- The hypothesis `0 < θ` of Lemma 8.5.5 is kept in every statement, even where a step does
-- not need it.
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {θ : ℝ} {q : ℝ → ℝ²}

/-- The open wedge with apex `q(t)`: `(p − q(t)) · u_α(t) < 0` and `(p − q(t)) · u_β(t) < 0`
(Definition 2.4.1, Lemma 8.5.5). -/
def lemma855W (θ : ℝ) (q : ℝ → ℝ²) (t : ℝ) : Set ℝ² :=
  {p | ⟪p - q t, u (Acute.al θ t)⟫ < 0 ∧ ⟪p - q t, u (Acute.be t)⟫ < 0}

/-- The wedge `W(t)` in coordinates. -/
def lemma855InW (θ : ℝ) (q : ℝ → ℝ²) (t x y : ℝ) : Prop :=
  (x - q t 0) * sin (θ - t) + (y - q t 1) * cos (θ - t) < 0 ∧
    -((x - q t 0) * sin t) + (y - q t 1) * cos t < 0

/-- Left end of the slice of `W(t)` at height `y`. -/
def lemma855L (q : ℝ → ℝ²) (t y : ℝ) : ℝ := q t 0 + (y - q t 1) * cos t / sin t

/-- Right end of the slice of `W(t)` at height `y`. -/
def lemma855R (θ : ℝ) (q : ℝ → ℝ²) (t y : ℝ) : ℝ :=
  q t 0 - (y - q t 1) * cos (θ - t) / sin (θ - t)

/-- The union `I_y` of the slices at height `y` of the wedges `W(t)`, `0 < t < θ`. -/
def lemma855Sl (θ : ℝ) (q : ℝ → ℝ²) (y : ℝ) : Set ℝ :=
  {x | ∃ t ∈ Ioo 0 θ, lemma855InW θ q t x y}

theorem lemma855_inner_al (θ : ℝ) (p r : ℝ²) (t : ℝ) :
    ⟪p - r, u (Acute.al θ t)⟫ = (p 0 - r 0) * sin (θ - t) + (p 1 - r 1) * cos (θ - t) := by
  simp [inner_eq]

theorem lemma855_inner_be (p r : ℝ²) (t : ℝ) :
    ⟪p - r, u (Acute.be t)⟫ = -((p 0 - r 0) * sin t) + (p 1 - r 1) * cos t := by
  simp [inner_eq]

theorem lemma855W_mem_iff (θ : ℝ) (q : ℝ → ℝ²) (t : ℝ) (p : ℝ²) :
    p ∈ lemma855W θ q t ↔ lemma855InW θ q t (p 0) (p 1) := by
  simp only [lemma855W, mem_ofPred_eq, lemma855_inner_al, lemma855_inner_be, lemma855InW]

theorem lemma855_isOpen_W (θ : ℝ) (q : ℝ → ℝ²) (t : ℝ) : IsOpen (lemma855W θ q t) :=
  (isOpen_lt (f := fun p : ℝ² => ⟪p - q t, u (Acute.al θ t)⟫) (by fun_prop)
    continuous_const).inter
    (isOpen_lt (f := fun p : ℝ² => ⟪p - q t, u (Acute.be t)⟫) (by fun_prop) continuous_const)

theorem lemma855_closure_W (θ : ℝ) (q : ℝ → ℝ²) (t : ℝ) :
    closure (lemma855W θ q t) ⊆
      {p | ⟪p - q t, u (Acute.al θ t)⟫ ≤ 0 ∧ ⟪p - q t, u (Acute.be t)⟫ ≤ 0} :=
  closure_minimal (fun _ hp => ⟨hp.1.le, hp.2.le⟩)
    ((isClosed_le (f := fun p : ℝ² => ⟪p - q t, u (Acute.al θ t)⟫) (by fun_prop)
      continuous_const).inter
      (isClosed_le (f := fun p : ℝ² => ⟪p - q t, u (Acute.be t)⟫) (by fun_prop)
        continuous_const))

/-! ## Slices of one wedge -/

section slice

variable (hθ0 : 0 < θ) (hθπ : θ < π)
include hθ0 hθπ

omit hθ0 in
theorem lemma855_sin_pos {t : ℝ} (ht : t ∈ Ioo 0 θ) : 0 < sin t :=
  sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])

omit hθ0 in
theorem lemma855_sin_sub_pos {t : ℝ} (ht : t ∈ Ioo 0 θ) : 0 < sin (θ - t) :=
  sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1])

/-- The slice of `W(t)` at height `y` is the open interval `(L_t(y), R_t(y))`, `0 < t < θ`. -/
theorem lemma855_slice_iff (q : ℝ → ℝ²) {t : ℝ} (ht : t ∈ Ioo 0 θ) (x y : ℝ) :
    lemma855InW θ q t x y ↔ lemma855L q t y < x ∧ x < lemma855R θ q t y := by
  have h1 := lemma855_sin_pos hθπ ht
  have h2 := lemma855_sin_sub_pos hθπ ht
  rw [lemma855InW, lemma855L, lemma855R, and_comm]
  apply and_congr
  · constructor
    · intro h
      have : (y - q t 1) * cos t / sin t < x - q t 0 := by
        rw [div_lt_iff₀ h1]; linarith
      linarith
    · intro h
      have := (div_lt_iff₀ h1).mp (by linarith : (y - q t 1) * cos t / sin t < x - q t 0)
      linarith
  · rw [show q t 0 - (y - q t 1) * cos (θ - t) / sin (θ - t) =
      q t 0 + (-(y - q t 1) * cos (θ - t)) / sin (θ - t) by ring]
    constructor
    · intro h
      have : x - q t 0 < (-(y - q t 1) * cos (θ - t)) / sin (θ - t) := by
        rw [lt_div_iff₀ h2]; linarith
      linarith
    · intro h
      have := (lt_div_iff₀ h2).mp
        (by linarith : x - q t 0 < (-(y - q t 1) * cos (θ - t)) / sin (θ - t))
      linarith

/-- The width of a slice: `R_t(y) − L_t(y) = (q₂(t) − y) sin θ / (sin t sin (θ − t))`. -/
theorem lemma855_R_sub_L (q : ℝ → ℝ²) {t : ℝ} (ht : t ∈ Ioo 0 θ) (y : ℝ) :
    lemma855R θ q t y - lemma855L q t y = (q t 1 - y) * sin θ / (sin t * sin (θ - t)) := by
  have h1 := lemma855_sin_pos hθπ ht
  have h2 := lemma855_sin_sub_pos hθπ ht
  have e : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
    rw [← sin_add]; ring_nf
  rw [lemma855L, lemma855R, e]
  field_simp
  ring

theorem lemma855_L_lt_R (q : ℝ → ℝ²) {t : ℝ} (ht : t ∈ Ioo 0 θ) {y : ℝ} (hy : y < q t 1) :
    lemma855L q t y < lemma855R θ q t y := by
  have e := lemma855_R_sub_L hθ0 hθπ q ht y
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have : 0 < lemma855R θ q t y - lemma855L q t y := by
    rw [e]
    exact div_pos (mul_pos (by linarith) hs)
      (mul_pos (lemma855_sin_pos hθπ ht) (lemma855_sin_sub_pos hθπ ht))
  linarith

/-- Every point of `W(t)`, `0 < t < θ`, lies strictly below the apex `q(t)`. -/
theorem lemma855_lt_of_inW (q : ℝ → ℝ²) {t x y : ℝ} (ht : t ∈ Ioo 0 θ)
    (hw : lemma855InW θ q t x y) : y < q t 1 := by
  obtain ⟨h1, h2⟩ := (lemma855_slice_iff hθ0 hθπ q ht x y).mp hw
  by_contra hc
  have e := lemma855_R_sub_L hθ0 hθπ q ht y
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hden := mul_pos (lemma855_sin_pos hθπ ht) (lemma855_sin_sub_pos hθπ ht)
  have : (q t 1 - y) * sin θ / (sin t * sin (θ - t)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.le) hden.le
  linarith

/-- `I_y` is the union of the slices `(L_t(y), R_t(y))`, `0 < t < θ`. -/
theorem lemma855_Sl_eq (q : ℝ → ℝ²) (y : ℝ) :
    lemma855Sl θ q y = ⋃ t ∈ Ioo 0 θ, Ioo (lemma855L q t y) (lemma855R θ q t y) := by
  ext x
  simp only [lemma855Sl, mem_ofPred_eq, mem_iUnion, mem_Ioo, exists_prop]
  constructor
  · rintro ⟨t, ht, hw⟩; exact ⟨t, ht, (lemma855_slice_iff hθ0 hθπ q ht x y).mp hw⟩
  · rintro ⟨t, ht, hw⟩; exact ⟨t, ht, (lemma855_slice_iff hθ0 hθπ q ht x y).mpr hw⟩

theorem lemma855_isOpen_slice (q : ℝ → ℝ²) (y : ℝ) : IsOpen (lemma855Sl θ q y) := by
  rw [lemma855_Sl_eq hθ0 hθπ q y]
  exact isOpen_biUnion fun _ _ => isOpen_Ioo

theorem lemma855_L_mem_closure (q : ℝ → ℝ²) {t y : ℝ} (ht : t ∈ Ioo 0 θ) (hy : y < q t 1) :
    Icc (lemma855L q t y) (lemma855R θ q t y) ⊆ closure (lemma855Sl θ q y) := by
  have hsub : Ioo (lemma855L q t y) (lemma855R θ q t y) ⊆ lemma855Sl θ q y := by
    rw [lemma855_Sl_eq hθ0 hθπ q y]
    exact subset_biUnion_of_mem (u := fun t => Ioo (lemma855L q t y) (lemma855R θ q t y)) ht
  rw [← closure_Ioo (lemma855_L_lt_R hθ0 hθπ q ht hy).ne]
  exact closure_mono hsub

/-- A point of the closed wedge at or above the apex height is the apex. -/
theorem lemma855_closure_cases (q : ℝ → ℝ²) {t : ℝ} (ht : t ∈ Ioo 0 θ) {p : ℝ²}
    (hp : p ∈ closure (lemma855W θ q t)) :
    (p 1 < q t 1 ∧ p 0 ∈ Icc (lemma855L q t (p 1)) (lemma855R θ q t (p 1))) ∨
      (p 0 = q t 0 ∧ p 1 = q t 1) := by
  have h := lemma855_closure_W θ q t hp
  simp only [mem_ofPred_eq, lemma855_inner_al, lemma855_inner_be] at h
  obtain ⟨hA, hB⟩ := h
  have h1 := lemma855_sin_pos hθπ ht
  have h2 := lemma855_sin_sub_pos hθπ ht
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  set x := p 0
  set y := p 1
  set a := q t 0
  set b := q t 1
  rcases lt_or_ge y b with hyb | hyb
  · left
    refine ⟨hyb, ?_, ?_⟩
    · have : (y - b) * cos t / sin t ≤ x - a := by rw [div_le_iff₀ h1]; linarith
      simp only [lemma855L]; linarith
    · have : x - a ≤ (-(y - b) * cos (θ - t)) / sin (θ - t) := by
        rw [le_div_iff₀ h2]; linarith
      simp only [lemma855R]
      rw [show a - (y - b) * cos (θ - t) / sin (θ - t) =
        a + (-(y - b) * cos (θ - t)) / sin (θ - t) by ring]
      linarith
  · right
    have e : (y - b) * sin θ = sin t * ((x - a) * sin (θ - t) + (y - b) * cos (θ - t)) +
        sin (θ - t) * (-((x - a) * sin t) + (y - b) * cos t) := by
      have : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
        rw [← sin_add]; ring_nf
      rw [this]; ring
    have hle : (y - b) * sin θ ≤ 0 := by
      rw [e]; nlinarith [mul_nonpos_of_nonneg_of_nonpos h1.le hA,
        mul_nonpos_of_nonneg_of_nonpos h2.le hB]
    have hyb' : y = b := le_antisymm (by nlinarith) hyb
    rw [hyb', sub_self, zero_mul, add_zero] at hA hB
    have hx1 : x - a ≤ 0 := by nlinarith
    have hx2 : 0 ≤ x - a := by nlinarith
    exact ⟨by linarith, hyb'⟩

end slice

/-! ## A path whose height rises strictly and then falls strictly -/

section path

variable {m : ℝ}

/-- The apex heights are at most the maximum `H = q₂(m)`. -/
theorem lemma855_apex_le (hm : m ∈ Ioo 0 θ) (hup : StrictMonoOn (fun t => q t 1) (Icc 0 m))
    (hdown : StrictAntiOn (fun t => q t 1) (Icc m θ)) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    q t 1 ≤ q m 1 := by
  rcases le_total t m with h | h
  · exact hup.monotoneOn ⟨ht.1, h⟩ ⟨hm.1.le, le_rfl⟩ h
  · exact hdown.antitoneOn ⟨le_rfl, hm.2.le⟩ ⟨h, ht.2⟩ h

theorem lemma855_apex_lt (hm : m ∈ Ioo 0 θ) (hup : StrictMonoOn (fun t => q t 1) (Icc 0 m))
    (hdown : StrictAntiOn (fun t => q t 1) (Icc m θ)) {t : ℝ} (ht : t ∈ Icc 0 θ)
    (htm : t ≠ m) : q t 1 < q m 1 := by
  rcases lt_or_gt_of_ne htm with h | h
  · exact hup ⟨ht.1, h.le⟩ ⟨hm.1.le, le_rfl⟩ h
  · exact hdown ⟨le_rfl, hm.2.le⟩ ⟨h.le, ht.2⟩ h

/-- The times whose apex lies above height `y` form an interval. -/
theorem lemma855_times_ordConnected
    (hup : StrictMonoOn (fun t => q t 1) (Icc 0 m))
    (hdown : StrictAntiOn (fun t => q t 1) (Icc m θ)) (y : ℝ) :
    OrdConnected {t | t ∈ Ioo 0 θ ∧ y < q t 1} := by
  refine ⟨fun a ha b hb c hc => ⟨⟨ha.1.1.trans_le hc.1, hc.2.trans_lt hb.1.2⟩, ?_⟩⟩
  rcases le_total c m with h | h
  · exact ha.2.trans_le (hup.monotoneOn ⟨ha.1.1.le, hc.1.trans h⟩
      ⟨ha.1.1.le.trans hc.1, h⟩ hc.1)
  · exact hb.2.trans_le (hdown.antitoneOn ⟨h, hc.2.trans hb.1.2.le⟩
      ⟨h.trans hc.2, hb.1.2.le⟩ hc.2)

theorem lemma855_continuousAt_coord (hq : ContinuousOn q (Icc 0 θ)) (i : Fin 2) {t : ℝ}
    (ht : t ∈ Ioo 0 θ) : ContinuousAt (fun t => q t i) t :=
  (PiLp.continuous_apply 2 _ i).continuousAt.comp (hq.continuousAt (Icc_mem_nhds ht.1 ht.2))

theorem lemma855_continuousAt_L (hθ0 : 0 < θ) (hθπ : θ < π) (hq : ContinuousOn q (Icc 0 θ))
    (y : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 θ) : ContinuousAt (fun t => lemma855L q t y) t := by
  unfold lemma855L
  exact (lemma855_continuousAt_coord hq 0 ht).add
    (((continuousAt_const.sub (lemma855_continuousAt_coord hq 1 ht)).mul
      continuous_cos.continuousAt).div continuous_sin.continuousAt
      (lemma855_sin_pos hθπ ht).ne')

theorem lemma855_continuousAt_R (hθ0 : 0 < θ) (hθπ : θ < π) (hq : ContinuousOn q (Icc 0 θ))
    (y : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 θ) : ContinuousAt (fun t => lemma855R θ q t y) t := by
  unfold lemma855R
  exact (lemma855_continuousAt_coord hq 0 ht).sub
    (((continuousAt_const.sub (lemma855_continuousAt_coord hq 1 ht)).mul
      (continuous_cos.comp (continuous_const.sub continuous_id)).continuousAt).div
      (continuous_sin.comp (continuous_const.sub continuous_id)).continuousAt
      (lemma855_sin_sub_pos hθπ ht).ne')

/-- **The slices overlap** (Lemma 8.5.5): the union `I_y` of the slices is preconnected. With
`lemma855_isOpen_slice`, it is an open interval. -/
theorem lemma855_isPreconnected_slice (hθ0 : 0 < θ) (hθπ : θ < π)
    (hq : ContinuousOn q (Icc 0 θ)) (hm : m ∈ Ioo 0 θ)
    (hup : StrictMonoOn (fun t => q t 1) (Icc 0 m))
    (hdown : StrictAntiOn (fun t => q t 1) (Icc m θ)) (y : ℝ) :
    IsPreconnected (lemma855Sl θ q y) := by
  set T := {t | t ∈ Ioo 0 θ ∧ y < q t 1}
  have e : lemma855Sl θ q y = (fun p : ℝ × ℝ => lemma855L q p.1 y +
      p.2 * (lemma855R θ q p.1 y - lemma855L q p.1 y)) '' (T ×ˢ Ioo 0 1) := by
    rw [lemma855_Sl_eq hθ0 hθπ q y]
    ext x
    simp only [mem_iUnion, mem_Ioo, exists_prop, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨t, ht, h1, h2⟩
      have hT' : y < q t 1 :=
        lemma855_lt_of_inW hθ0 hθπ q ht ((lemma855_slice_iff hθ0 hθπ q ht x y).mpr ⟨h1, h2⟩)
      have hd : 0 < lemma855R θ q t y - lemma855L q t y := by linarith
      refine ⟨t, (x - lemma855L q t y) / (lemma855R θ q t y - lemma855L q t y),
        ⟨⟨ht, hT'⟩, ?_, ?_⟩, ?_⟩
      · exact div_pos (by linarith) hd
      · rw [div_lt_one hd]; linarith
      · field_simp; ring
    · rintro ⟨t, s, ⟨⟨ht, hT'⟩, hs0, hs1⟩, rfl⟩
      have hd : 0 < lemma855R θ q t y - lemma855L q t y := by
        linarith [lemma855_L_lt_R hθ0 hθπ q ht hT']
      exact ⟨t, ht, by nlinarith, by nlinarith⟩
  rw [e]
  refine ((lemma855_times_ordConnected hup hdown y).isPreconnected.prod
    isPreconnected_Ioo).image _ ?_
  have hL : ContinuousOn (fun t => lemma855L q t y) T := fun t ht =>
    (lemma855_continuousAt_L hθ0 hθπ hq y ht.1).continuousWithinAt
  have hR : ContinuousOn (fun t => lemma855R θ q t y) T := fun t ht =>
    (lemma855_continuousAt_R hθ0 hθπ hq y ht.1).continuousWithinAt
  have hsub : MapsTo Prod.fst (T ×ˢ Ioo (0 : ℝ) 1) T := fun p hp => hp.1
  have hL' := hL.comp continuousOn_fst hsub
  have hR' := hR.comp continuousOn_fst hsub
  exact hL'.add (continuousOn_snd.mul (hR'.sub hL'))

/-- **No wedge reaches height `H`** (Lemma 8.5.5). -/
theorem lemma855_slice_eq_empty (hθ0 : 0 < θ) (hθπ : θ < π) (hm : m ∈ Ioo 0 θ)
    (hup : StrictMonoOn (fun t => q t 1) (Icc 0 m))
    (hdown : StrictAntiOn (fun t => q t 1) (Icc m θ)) {y : ℝ} (hy : q m 1 ≤ y) :
    lemma855Sl θ q y = ∅ := by
  ext x
  simp only [lemma855Sl, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro t ht hw
  have h1 := lemma855_lt_of_inW hθ0 hθπ q ht hw
  have h2 := lemma855_apex_le hm hup hdown (Ioo_subset_Icc_self ht)
  linarith

theorem lemma855_slice_nonempty (hθ0 : 0 < θ) (hθπ : θ < π) (hm : m ∈ Ioo 0 θ) {y : ℝ}
    (hy : y < q m 1) : (lemma855Sl θ q y).Nonempty := by
  have h := lemma855_L_lt_R hθ0 hθπ q hm hy
  refine ⟨(lemma855L q m y + lemma855R θ q m y) / 2, m, hm, ?_⟩
  rw [lemma855_slice_iff hθ0 hθπ q hm]
  constructor <;> linarith

/-- **At an apex** (Lemma 8.5.5): an apex `q(t)` below height `H` lies in the closure of the
slice at its own height, by limits of left ends from nearby times with higher apices. -/
theorem lemma855_apex_mem_closure (hθ0 : 0 < θ) (hθπ : θ < π)
    (hq : ContinuousOn q (Icc 0 θ)) (hm : m ∈ Ioo 0 θ)
    (hup : StrictMonoOn (fun t => q t 1) (Icc 0 m))
    (hdown : StrictAntiOn (fun t => q t 1) (Icc m θ)) {t : ℝ} (ht : t ∈ Ioo 0 θ)
    (htH : q t 1 < q m 1) : q t 0 ∈ closure (lemma855Sl θ q (q t 1)) := by
  have hLt : lemma855L q t (q t 1) = q t 0 := by simp [lemma855L]
  have htend : Tendsto (fun t' => lemma855L q t' (q t 1)) (𝓝 t) (𝓝 (q t 0)) := by
    rw [← hLt]; exact (lemma855_continuousAt_L hθ0 hθπ hq (q t 1) ht).tendsto
  have key : ∀ t' ∈ Ioo 0 θ, q t 1 < q t' 1 →
      lemma855L q t' (q t 1) ∈ closure (lemma855Sl θ q (q t 1)) := fun t' ht' hlt =>
    lemma855_L_mem_closure hθ0 hθπ q ht' hlt
      ⟨le_rfl, (lemma855_L_lt_R hθ0 hθπ q ht' hlt).le⟩
  have htm : t ≠ m := by rintro rfl; exact lt_irrefl _ htH
  rcases lt_or_gt_of_ne htm with h | h
  · refine isClosed_closure.mem_of_tendsto (htend.mono_left (nhdsWithin_le_nhds (s := Ioi t)))
      ?_
    filter_upwards [Ioo_mem_nhdsGT h] with t' ht'
    exact key t' ⟨ht.1.trans ht'.1, ht'.2.trans hm.2⟩
      (hup ⟨ht.1.le, h.le⟩ ⟨(ht.1.trans ht'.1).le, ht'.2.le⟩ ht'.1)
  · refine isClosed_closure.mem_of_tendsto (htend.mono_left (nhdsWithin_le_nhds (s := Iio t)))
      ?_
    filter_upwards [Ioo_mem_nhdsLT h] with t' ht'
    exact key t' ⟨hm.1.trans ht'.1, ht'.2.trans ht.2⟩
      (hdown ⟨ht'.1.le, (ht'.2.trans ht.2).le⟩ ⟨h.le, ht.2.le⟩ ht'.2)

/-- **A boundary point of a wedge below height `H` lies in the closure of its slice**
(Lemma 8.5.5: "a point on a boundary ray below the apex is an endpoint of a slice. At an apex,
take limits from nearby times with higher apices"). -/
theorem lemma855_frontier_mem_closure (hθ0 : 0 < θ) (hθπ : θ < π)
    (hq : ContinuousOn q (Icc 0 θ)) (hm : m ∈ Ioo 0 θ)
    (hup : StrictMonoOn (fun t => q t 1) (Icc 0 m))
    (hdown : StrictAntiOn (fun t => q t 1) (Icc m θ)) {t : ℝ} (ht : t ∈ Ioo 0 θ) {p : ℝ²}
    (hp : p ∈ frontier (lemma855W θ q t)) (hpH : p 1 < q m 1) :
    p 0 ∈ closure (lemma855Sl θ q (p 1)) := by
  rcases lemma855_closure_cases hθ0 hθπ q ht (frontier_subset_closure hp) with h | h
  · exact lemma855_L_mem_closure hθ0 hθπ q ht h.1 h.2
  · rw [h.1, h.2]
    exact lemma855_apex_mem_closure hθ0 hθπ hq hm hup hdown ht (h.2 ▸ hpH)

/-- **Sideways motion near the floor** (Lemma 8.5.5): with `C = max(0, −cot θ)`,
`I_y ⊆ I_0 + [−Cy, Cy]` for `y ≥ 0`. -/
theorem lemma855_infDist_le (hθ0 : 0 < θ) (hθπ : θ < π) {y x : ℝ} (hy : 0 ≤ y)
    (hx : x ∈ lemma855Sl θ q y) :
    infDist x (lemma855Sl θ q 0) ≤ max 0 (-(cos θ / sin θ)) * y := by
  obtain ⟨t, ht, hw⟩ := hx
  have hyt := lemma855_lt_of_inW hθ0 hθπ q ht hw
  obtain ⟨h1, h2⟩ := (lemma855_slice_iff hθ0 hθπ q ht x y).mp hw
  set C := max 0 (-(cos θ / sin θ))
  have hst := lemma855_sin_pos hθπ ht
  have hsθt := lemma855_sin_sub_pos hθπ ht
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hC : -C ≤ cos θ / sin θ := by have := le_max_right 0 (-(cos θ / sin θ)); linarith
  have hC0 : 0 ≤ C := le_max_left _ _
  have hcot1 : cos θ / sin θ ≤ cos t / sin t := by
    rw [div_le_div_iff₀ hs hst]
    have : 0 ≤ sin (θ - t) := hsθt.le
    rw [sin_sub] at this; linarith
  have hcot2 : cos θ / sin θ ≤ cos (θ - t) / sin (θ - t) := by
    rw [div_le_div_iff₀ hs hsθt]
    have : 0 ≤ sin (θ - (θ - t)) := by rw [sub_sub_cancel]; exact hst.le
    rw [sin_sub] at this; linarith
  have eL : lemma855L q t y = lemma855L q t 0 + y * (cos t / sin t) := by
    simp only [lemma855L]; ring
  have eR : lemma855R θ q t y = lemma855R θ q t 0 - y * (cos (θ - t) / sin (θ - t)) := by
    simp only [lemma855R]; ring
  have hL0 : lemma855L q t 0 - C * y < x := by
    have : -C * y ≤ y * (cos t / sin t) := by nlinarith
    linarith
  have hR0 : x < lemma855R θ q t 0 + C * y := by
    have : -C * y ≤ y * (cos (θ - t) / sin (θ - t)) := by nlinarith
    linarith
  have h0t : (0 : ℝ) < q t 1 := hy.trans_lt hyt
  have hLR := lemma855_L_lt_R hθ0 hθπ q ht h0t
  have hsub : Ioo (lemma855L q t 0) (lemma855R θ q t 0) ⊆ lemma855Sl θ q 0 := by
    rw [lemma855_Sl_eq hθ0 hθπ q 0]
    exact subset_biUnion_of_mem (u := fun t => Ioo (lemma855L q t 0) (lemma855R θ q t 0)) ht
  set z := max (lemma855L q t 0) (min x (lemma855R θ q t 0))
  have hz : z ∈ Icc (lemma855L q t 0) (lemma855R θ q t 0) :=
    ⟨le_max_left _ _, max_le hLR.le (min_le_right _ _)⟩
  calc infDist x (lemma855Sl θ q 0)
      ≤ infDist x (Ioo (lemma855L q t 0) (lemma855R θ q t 0)) :=
        infDist_le_infDist_of_subset hsub (nonempty_Ioo.mpr hLR)
    _ = infDist x (Icc (lemma855L q t 0) (lemma855R θ q t 0)) := by
        rw [← closure_Ioo hLR.ne, infDist_closure]
    _ ≤ dist x z := infDist_le_dist_of_mem hz
    _ ≤ C * y := by
        rw [Real.dist_eq, abs_le]
        constructor
        · have : z ≤ x + C * y :=
            max_le (by linarith) ((min_le_left _ _).trans (by nlinarith))
          linarith
        · have : x - C * y ≤ z :=
            le_max_of_le_right (le_min (by nlinarith) (by linarith))
          linarith

theorem lemma855_infDist_le_of_closure (hθ0 : 0 < θ) (hθπ : θ < π) {y x : ℝ} (hy : 0 ≤ y)
    (hx : x ∈ closure (lemma855Sl θ q y)) :
    infDist x (lemma855Sl θ q 0) ≤ max 0 (-(cos θ / sin θ)) * y :=
  closure_minimal (fun _ hx' => lemma855_infDist_le hθ0 hθπ hy hx')
    (isClosed_le (continuous_infDist_pt _) continuous_const) hx

end path

/-! ## The arc `Σ` and the swept region -/

section arc

variable {m μ H : ℝ} {γ : ℝ → ℝ²}

theorem lemma855_eq_of_coords {p r : ℝ²} (h0 : p 0 = r 0) (h1 : p 1 = r 1) : p = r := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- **The ends of the base lie in the closure of the floor slice** (Lemma 8.5.5: "as `y`
decreases to zero the two ends on `Σ` tend to the ends of the base, so these lie in `cl I_0`").
-/
theorem lemma855_base_mem_closure (hθ0 : 0 < θ) (hθπ : θ < π)
    (hq : ContinuousOn q (Icc 0 θ)) (hm : m ∈ Ioo 0 θ)
    (hup : StrictMonoOn (fun t => q t 1) (Icc 0 m))
    (hdown : StrictAntiOn (fun t => q t 1) (Icc m θ)) (hqH : q m 1 = H)
    (hγ : ContinuousOn γ (Icc 0 1)) (hμ : μ ∈ Ioo 0 1)
    (hγup : StrictMonoOn (fun s => γ s 1) (Icc 0 μ))
    (hγdown : StrictAntiOn (fun s => γ s 1) (Icc μ 1)) (hγ0 : γ 0 1 = 0) (hγ1 : γ 1 1 = 0)
    (hγH : γ μ 1 = H)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, 0 < γ s 1 → γ s 1 < H →
      ∃ t ∈ Ioo 0 θ, γ s ∈ frontier (lemma855W θ q t)) :
    γ 0 0 ∈ closure (lemma855Sl θ q 0) ∧ γ 1 0 ∈ closure (lemma855Sl θ q 0) := by
  set C := max 0 (-(cos θ / sin θ))
  have hH : 0 < H := by
    have := hγup ⟨le_rfl, hμ.1.le⟩ ⟨hμ.1.le, le_rfl⟩ hμ.1
    simp only at this; linarith
  have hne := lemma855_slice_nonempty (q := q) hθ0 hθπ hm (show (0 : ℝ) < q m 1 by linarith)
  -- the bound at an interior point of `Σ`
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1, 0 < γ s 1 → γ s 1 < H →
      infDist (γ s 0) (lemma855Sl θ q 0) ≤ C * γ s 1 := fun s hs h0 hH' => by
    obtain ⟨t, ht, hfr⟩ := hbd s hs h0 hH'
    exact lemma855_infDist_le_of_closure hθ0 hθπ h0.le
      (lemma855_frontier_mem_closure hθ0 hθπ hq hm hup hdown ht hfr (by linarith))
  have hc0 := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hc1 := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  have endpoint : ∀ (s₀ : ℝ) (l : Filter ℝ) [l.NeBot], s₀ ∈ Icc (0 : ℝ) 1 → γ s₀ 1 = 0 →
      Tendsto γ l (𝓝 (γ s₀)) →
      (∀ᶠ s in l, s ∈ Icc (0 : ℝ) 1 ∧ 0 < γ s 1 ∧ γ s 1 < H) →
      γ s₀ 0 ∈ closure (lemma855Sl θ q 0) := by
    intro s₀ l _ hs₀ hy₀ hT hev
    have hT0 : Tendsto (fun s => infDist (γ s 0) (lemma855Sl θ q 0)) l
        (𝓝 (infDist (γ s₀ 0) (lemma855Sl θ q 0))) :=
      ((continuous_infDist_pt _).tendsto _).comp ((hc0.tendsto _).comp hT)
    have hT1 : Tendsto (fun s => C * γ s 1) l (𝓝 (C * γ s₀ 1)) :=
      (((hc1.tendsto _).comp hT)).const_mul C
    rw [hy₀, mul_zero] at hT1
    have hle := le_of_tendsto_of_tendsto hT0 hT1
      (hev.mono fun s hs => hbound s hs.1 hs.2.1 hs.2.2)
    rw [mem_closure_iff_infDist_zero hne]
    exact le_antisymm hle infDist_nonneg
  constructor
  · refine endpoint 0 (𝓝[>] 0) ⟨le_rfl, zero_le_one⟩ hγ0 ?_ ?_
    · exact ((hγ 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT zero_lt_one)).tendsto
    · filter_upwards [Ioo_mem_nhdsGT hμ.1] with s hs
      refine ⟨⟨hs.1.le, hs.2.le.trans hμ.2.le⟩, ?_, ?_⟩
      · have := hγup ⟨le_rfl, hμ.1.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
        simp only at this; linarith
      · have := hγup ⟨hs.1.le, hs.2.le⟩ ⟨hμ.1.le, le_rfl⟩ hs.2
        simp only at this; linarith
  · refine endpoint 1 (𝓝[<] 1) ⟨zero_le_one, le_rfl⟩ hγ1 ?_ ?_
    · exact ((hγ 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLT zero_lt_one)).tendsto
    · filter_upwards [Ioo_mem_nhdsLT hμ.2] with s hs
      refine ⟨⟨hμ.1.le.trans hs.1.le, hs.2.le⟩, ?_, ?_⟩
      · have := hγdown ⟨hs.1.le, hs.2.le⟩ ⟨hμ.2.le, le_rfl⟩ hs.2
        simp only at this; linarith
      · have := hγdown ⟨le_rfl, hμ.2.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
        simp only at this; linarith

/-- A preconnected set avoiding two distinct points of its closure is the open interval between
them. -/
theorem lemma855_eq_Ioo {U : Set ℝ} (hU : IsPreconnected U) {a b : ℝ} (hab : a ≠ b)
    (ha : a ∉ U) (hb : b ∉ U) (hac : a ∈ closure U) (hbc : b ∈ closure U) :
    U = Ioo (min a b) (max a b) := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    exact FiveSofa.eq_Ioo_of_mem_closure hU h ha hb hac hbc
  · rw [min_eq_right h.le, max_eq_left h.le]
    exact FiveSofa.eq_Ioo_of_mem_closure hU h hb ha hbc hac

/-- **Each slice of the swept region** (Lemma 8.5.5): for `0 ≤ y < H`, the union `I_y` of the
slices at height `y` is exactly the open interval between the two points of `Σ` at height
`y`. -/
theorem lemma855_slice_eq (hθ0 : 0 < θ) (hθπ : θ < π)
    (hq : ContinuousOn q (Icc 0 θ)) (hm : m ∈ Ioo 0 θ)
    (hup : StrictMonoOn (fun t => q t 1) (Icc 0 m))
    (hdown : StrictAntiOn (fun t => q t 1) (Icc m θ)) (hqH : q m 1 = H)
    (hγ : ContinuousOn γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1)) (hμ : μ ∈ Ioo 0 1)
    (hγup : StrictMonoOn (fun s => γ s 1) (Icc 0 μ))
    (hγdown : StrictAntiOn (fun s => γ s 1) (Icc μ 1)) (hγ0 : γ 0 1 = 0) (hγ1 : γ 1 1 = 0)
    (hγH : γ μ 1 = H)
    (hmiss : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo 0 θ, γ s ∉ lemma855W θ q t)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, 0 < γ s 1 → γ s 1 < H →
      ∃ t ∈ Ioo 0 θ, γ s ∈ frontier (lemma855W θ q t))
    {y : ℝ} (hy0 : 0 ≤ y) (hyH : y < H) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 μ) (hs₂ : s₂ ∈ Icc μ 1)
    (h₁ : γ s₁ 1 = y) (h₂ : γ s₂ 1 = y) :
    lemma855Sl θ q y = Ioo (min (γ s₁ 0) (γ s₂ 0)) (max (γ s₁ 0) (γ s₂ 0)) := by
  have hs₁' : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hs₁.1, hs₁.2.trans hμ.2.le⟩
  have hs₂' : s₂ ∈ Icc (0 : ℝ) 1 := ⟨hμ.1.le.trans hs₂.1, hs₂.2⟩
  have notin : ∀ s ∈ Icc (0 : ℝ) 1, γ s 0 ∉ lemma855Sl θ q (γ s 1) := by
    rintro s hs ⟨t, ht, hw⟩
    exact hmiss s hs t ht ((lemma855W_mem_iff θ q t (γ s)).mpr hw)
  have hne : γ s₁ 0 ≠ γ s₂ 0 ∧ γ s₁ 0 ∈ closure (lemma855Sl θ q y) ∧
      γ s₂ 0 ∈ closure (lemma855Sl θ q y) := by
    rcases eq_or_lt_of_le hy0 with hy | hy
    · subst hy
      have e₁ : s₁ = 0 := hγup.injOn hs₁ ⟨le_rfl, hμ.1.le⟩ (by simp only; rw [h₁, hγ0])
      have e₂ : s₂ = 1 := hγdown.injOn hs₂ ⟨hμ.2.le, le_rfl⟩ (by simp only; rw [h₂, hγ1])
      subst e₁ e₂
      obtain ⟨c₀, c₁⟩ := lemma855_base_mem_closure hθ0 hθπ hq hm hup hdown hqH hγ hμ hγup
        hγdown hγ0 hγ1 hγH hbd
      refine ⟨fun h => ?_, c₀, c₁⟩
      have := hinj ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (lemma855_eq_of_coords h (by rw [hγ0, hγ1]))
      exact zero_ne_one this
    · have hfr : ∀ s ∈ Icc (0 : ℝ) 1, γ s 1 = y → γ s 0 ∈ closure (lemma855Sl θ q y) := by
        intro s hs hsy
        obtain ⟨t, ht, hf⟩ := hbd s hs (by rw [hsy]; exact hy) (by rw [hsy]; exact hyH)
        have := lemma855_frontier_mem_closure hθ0 hθπ hq hm hup hdown ht hf
          (by rw [hsy, hqH]; exact hyH)
        rwa [hsy] at this
      refine ⟨fun h => ?_, hfr s₁ hs₁' h₁, hfr s₂ hs₂' h₂⟩
      have e := hinj hs₁' hs₂' (lemma855_eq_of_coords h (by rw [h₁, h₂]))
      subst e
      have : s₁ = μ := le_antisymm hs₁.2 hs₂.1
      subst this
      exact absurd (h₁.symm.trans hγH) hyH.ne
  have hU := lemma855_isPreconnected_slice (q := q) hθ0 hθπ hq hm hup hdown y
  exact lemma855_eq_Ioo hU hne.1 (h₁ ▸ notin s₁ hs₁') (h₂ ▸ notin s₂ hs₂') hne.2.1 hne.2.2

/-- **Lemma 8.5.5 (The region swept by the wedges).** Let `0 < θ < π` and let
`q : [0, θ] → ℝ²` be continuous, starting and ending on the floor, with height rising strictly
on `[0, m]` to `H = q₂(m)` and falling strictly on `[m, θ]`. Let `Σ = γ([0, 1])` be a simple
arc (`γ` continuous and injective on `[0, 1]`) between two floor points, with height rising
strictly on `[0, μ]` to `H = γ₂(μ)` and falling strictly on `[μ, 1]`. Suppose `Σ` misses every
open wedge `W(t)`, `0 < t < θ`, and every point of `Σ` at height strictly between `0` and `H`
lies on the boundary of some `W(t)`, `0 < t < θ`. Then the union of the `W(t)`, `0 < t < θ`,
meets the closed upper half-plane exactly in the set of points `p` with `0 ≤ p₂ < H` that lie
strictly between the two points of `Σ` at height `p₂`.

At height `0` those two points are the ends of the base, so this set is the open region
bounded by `Σ` and its base, together with the open base (see the module docstring for this
identification with the printed "interior of the curve"). -/
theorem lemma855 (hθ0 : 0 < θ) (hθπ : θ < π)
    (hq : ContinuousOn q (Icc 0 θ)) (hq0 : q 0 1 = 0) (hqθ : q θ 1 = 0) (hm : m ∈ Ioo 0 θ)
    (hup : StrictMonoOn (fun t => q t 1) (Icc 0 m))
    (hdown : StrictAntiOn (fun t => q t 1) (Icc m θ)) (hqH : q m 1 = H)
    (hγ : ContinuousOn γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1)) (hμ : μ ∈ Ioo 0 1)
    (hγup : StrictMonoOn (fun s => γ s 1) (Icc 0 μ))
    (hγdown : StrictAntiOn (fun s => γ s 1) (Icc μ 1)) (hγ0 : γ 0 1 = 0) (hγ1 : γ 1 1 = 0)
    (hγH : γ μ 1 = H)
    (hmiss : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo 0 θ, γ s ∉ lemma855W θ q t)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, 0 < γ s 1 → γ s 1 < H →
      ∃ t ∈ Ioo 0 θ, γ s ∈ frontier (lemma855W θ q t)) :
    (⋃ t ∈ Ioo 0 θ, lemma855W θ q t) ∩ {p | 0 ≤ p 1} =
      {p | 0 ≤ p 1 ∧ p 1 < H ∧ ∃ s₁ ∈ Icc 0 μ, ∃ s₂ ∈ Icc μ 1, γ s₁ 1 = p 1 ∧ γ s₂ 1 = p 1 ∧
        p 0 ∈ Ioo (min (γ s₁ 0) (γ s₂ 0)) (max (γ s₁ 0) (γ s₂ 0))} := by
  have hmem : ∀ p : ℝ², p ∈ (⋃ t ∈ Ioo 0 θ, lemma855W θ q t) ↔ p 0 ∈ lemma855Sl θ q (p 1) := by
    intro p
    simp only [mem_iUnion, exists_prop, lemma855W_mem_iff]
    rfl
  have hc1 := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  have hγc : ContinuousOn (fun s => γ s 1) (Icc 0 1) := hc1.comp_continuousOn hγ
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, hmem]
  constructor
  · rintro ⟨hp, hp0⟩
    have hpH : p 1 < H := by
      by_contra hc
      rw [lemma855_slice_eq_empty hθ0 hθπ hm hup hdown (by rw [hqH]; exact not_lt.mp hc)] at hp
      exact hp
    obtain ⟨s₁, hs₁, e₁⟩ := intermediate_value_Icc hμ.1.le
      (hγc.mono (Icc_subset_Icc le_rfl hμ.2.le)) (show p 1 ∈ Icc (γ 0 1) (γ μ 1) by
        rw [hγ0, hγH]; exact ⟨hp0, hpH.le⟩)
    obtain ⟨s₂, hs₂, e₂⟩ := intermediate_value_Icc' hμ.2.le
      (hγc.mono (Icc_subset_Icc hμ.1.le le_rfl)) (show p 1 ∈ Icc (γ 1 1) (γ μ 1) by
        rw [hγ1, hγH]; exact ⟨hp0, hpH.le⟩)
    refine ⟨hp0, hpH, s₁, hs₁, s₂, hs₂, e₁, e₂, ?_⟩
    rw [← lemma855_slice_eq hθ0 hθπ hq hm hup hdown hqH hγ hinj hμ hγup hγdown hγ0 hγ1 hγH
      hmiss hbd hp0 hpH hs₁ hs₂ e₁ e₂]
    exact hp
  · rintro ⟨hp0, hpH, s₁, hs₁, s₂, hs₂, e₁, e₂, hx⟩
    refine ⟨?_, hp0⟩
    rw [lemma855_slice_eq hθ0 hθπ hq hm hup hdown hqH hγ hinj hμ hγup hγdown hγ0 hγ1 hγH
      hmiss hbd hp0 hpH hs₁ hs₂ e₁ e₂]
    exact hx

end arc

end AngledSofa.Paper
