import SofaProof.Paper.JordanLoop

/-!
# The Jordan curve theorem for a curve with a straight piece

A *Jordan curve* is given here by a continuous `1`-periodic map `Γ : ℝ → ℝ²` that is injective
on `[0, 1)` (`JCurve`); its trace is `range Γ`.  We prove:

* `JCurve.subset_closure_comp`: every connected component of `ℝ² \ range Γ` has the whole curve
  in its closure (since arcs do not separate the plane, `isConnected_compl_arc`);
* `jordan_of_seg`: if, in addition, the curve is the trace of a closed cycle of arcs `C`
  (`Wind.IsClosedCyc`) one of which is a straight segment `[P, Q]` whose midpoint lies on no
  other arc, then `ℝ² \ range Γ` has exactly two components: a bounded one `inside` and an
  unbounded one `outside`, both connected and open, each with the whole curve in its closure.
  The winding number of the cycle is `0` on the outside and constant `±1` on the inside; just
  left of the segment (seen from `P` toward `Q`) it is one more than just right of it.

The segment is used twice: near its midpoint a small disc meets the curve only along a diameter,
so every component contains one of the two half-discs (at most two components), and the winding
number jumps by one across it (at least two components).
-/

noncomputable section

namespace AngledSofa.Jordan

open Real Set Filter Topology Bornology Metric
open Sofa hiding toC norm_toC toC_re toC_im
open AngledSofa.Wind
open scoped RealInnerProductSpace

/-- **A Jordan curve**: a continuous `1`-periodic map, injective on `[0, 1)`. -/
structure JCurve (Γ : ℝ → ℝ²) : Prop where
  cont : Continuous Γ
  per : Function.Periodic Γ 1
  inj : InjOn Γ (Ico 0 1)

/-- The union of the bounded components of `ℝ² \ J` (the inside of a Jordan curve `J`). -/
def inside (J : Set ℝ²) : Set ℝ² := {p | p ∉ J ∧ IsBounded (connectedComponentIn Jᶜ p)}

/-- The union of the unbounded components of `ℝ² \ J` (the outside of a Jordan curve `J`). -/
def outside (J : Set ℝ²) : Set ℝ² := {p | p ∉ J ∧ ¬ IsBounded (connectedComponentIn Jᶜ p)}

namespace JCurve

variable {Γ : ℝ → ℝ²} (hΓ : JCurve Γ)
include hΓ

theorem eq_fract (s : ℝ) : Γ s = Γ (Int.fract s) := by
  have := hΓ.per.sub_int_mul_eq (n := ⌊s⌋) (x := s)
  rw [mul_one] at this
  rw [Int.fract, this]

theorem eq_add_int (s : ℝ) (n : ℤ) : Γ (s + n) = Γ s := by
  have := hΓ.per.int_mul n s
  rwa [mul_one] at this

/-- Injectivity on any interval of length less than one. -/
theorem eq_of_eq {s t : ℝ} (h : Γ s = Γ t) (hst : |s - t| < 1) : s = t := by
  rw [hΓ.eq_fract s, hΓ.eq_fract t] at h
  have hf := hΓ.inj ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
    ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ h
  rw [Int.fract, Int.fract] at hf
  have hk : s - t = ((⌊s⌋ - ⌊t⌋ : ℤ) : ℝ) := by push_cast; linarith
  rw [hk] at hst
  have : |(⌊s⌋ - ⌊t⌋ : ℤ)| < 1 := by exact_mod_cast hst
  have h0 : ⌊s⌋ - ⌊t⌋ = 0 := by rw [abs_lt] at this; omega
  rw [h0] at hk
  simp at hk
  linarith

theorem injOn_of_lt {a b : ℝ} (hab : b - a < 1) : InjOn Γ (Icc a b) := fun s hs t ht h =>
  hΓ.eq_of_eq h (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])

/-- The trace is the image of any closed interval of length one. -/
theorem range_eq (c : ℝ) : range Γ = Γ '' Icc c (c + 1) := by
  refine subset_antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨s, rfl⟩
  refine ⟨Int.fract (s - c) + c, ⟨by linarith [Int.fract_nonneg (s - c)],
    by linarith [Int.fract_lt_one (s - c)]⟩, ?_⟩
  rw [Int.fract, show s - c - ⌊s - c⌋ + c = s + ((-⌊s - c⌋ : ℤ) : ℝ) by push_cast; ring,
    hΓ.eq_add_int]

theorem isCompact_range : IsCompact (range Γ) := by
  rw [hΓ.range_eq 0]; exact isCompact_Icc.image hΓ.cont

theorem isClosed_range : IsClosed (range Γ) := hΓ.isCompact_range.isClosed

/-- **Every component of the complement has the whole curve in its closure.** -/
theorem subset_closure_comp {x : ℝ²} (hx : x ∉ range Γ) :
    range Γ ⊆ closure (connectedComponentIn (range Γ)ᶜ x) := by
  set V := connectedComponentIn (range Γ)ᶜ x
  have hO : IsOpen (range Γ)ᶜ := hΓ.isClosed_range.isOpen_compl
  rintro _ ⟨s₀, rfl⟩
  by_contra hy
  -- a parameter interval around `s₀` mapped outside `closure V`
  have hev : ∀ᶠ t in 𝓝 s₀, Γ t ∉ closure V :=
    hΓ.cont.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hy)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hnear : ∀ t, |t - s₀| < δ → Γ t ∉ closure V := fun t ht =>
    hball (by rw [Real.dist_eq]; exact ht.trans_le (min_le_left _ _))
  set a := s₀ + δ / 2
  set b := s₀ + 1 - δ / 2
  have hab : a ≤ b := by simp only [a, b]; linarith
  set A := Γ '' Icc a b
  have hAc : IsConnected Aᶜ :=
    isConnected_compl_arc hab hΓ.cont.continuousOn (hΓ.injOn_of_lt (by simp only [a, b]; linarith))
  have hAJ : A ⊆ range Γ := image_subset_range _ _
  have hxA : x ∈ Aᶜ := fun h => hx (hAJ h)
  have hyA : Γ s₀ ∈ Aᶜ := by
    rintro ⟨t, ⟨h1, h2⟩, e⟩
    simp only [a, b] at h1 h2
    have := hΓ.eq_of_eq e (by rw [abs_lt]; constructor <;> linarith)
    linarith
  -- `Aᶜ ⊆ V ∪ (closure V)ᶜ`
  have hcover : Aᶜ ⊆ V ∪ (closure V)ᶜ := by
    intro z hzA
    by_cases hzV : z ∈ closure V
    · left
      by_cases hzJ : z ∈ range Γ
      · exfalso
        rw [hΓ.range_eq (s₀ - δ / 2)] at hzJ
        obtain ⟨t, ⟨h2, h3⟩, rfl⟩ := hzJ
        by_cases h1 : t < a
        · simp only [a] at h1
          exact hnear t (by rw [abs_lt]; constructor <;> linarith) hzV
        · exact hzA ⟨t, ⟨not_lt.1 h1, by simp only [b]; linarith⟩, rfl⟩
      · exact mem_comp_of_mem_closure hO hzJ hzV
    · right; exact hzV
  have hsub := hAc.isPreconnected.subset_left_of_subset_union hO.connectedComponentIn
    isClosed_closure.isOpen_compl
    (Set.disjoint_left.2 fun z hz hz' => hz' (subset_closure hz)) hcover
    ⟨x, hxA, mem_connectedComponentIn hx⟩
  exact (connectedComponentIn_subset _ _ (hsub hyA)) ⟨s₀, rfl⟩

end JCurve

/-! ## A Jordan curve with a straight piece -/

/-- **The hypotheses of `jordan_of_seg`**: `Γ` is a Jordan curve whose trace is the trace of a
closed cycle `C` of continuous arcs; the arc `C i₀` is the segment `[P, Q]`, `P ≠ Q`, and the
midpoint of the segment lies on no other arc. -/
structure SegHyp {n : ℕ} (Γ : ℝ → ℝ²) (C : Fin n → Arc) (i₀ : Fin n) (P Q : ℝ²) : Prop where
  jc : JCurve Γ
  closed : IsClosedCyc C
  good : AllGood C
  supp_eq : supp C = range Γ
  seg : C i₀ = Arc.seg P Q
  ne : P ≠ Q
  mid : ∀ i, i ≠ i₀ → P + (1 / 2 : ℝ) • (Q - P) ∉ (C i).img

/-- The left normal `(-d₂, d₁)` of a vector `d`. -/
def lnrm (d : ℝ²) : ℝ² := !₂[-(d 1), d 0]

/-- The point at signed distance `e ‖Q - P‖` from the midpoint of `[P, Q]` along the left
normal. -/
def sidePt (P Q : ℝ²) (e : ℝ) : ℝ² := (P + (1 / 2 : ℝ) • (Q - P)) + e • lnrm (Q - P)

theorem norm_lnrm (d : ℝ²) : ‖lnrm d‖ = ‖d‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [lnrm, add_comm]

theorem norm_sq_eq' (w : ℝ²) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [sq_abs]

theorem sq_add_sq_pos {w : ℝ²} (hw : w ≠ 0) : 0 < w 0 ^ 2 + w 1 ^ 2 := by
  rw [← norm_sq_eq']; exact pow_pos (norm_pos_iff.2 hw) 2

theorem toC_lnrm (d : ℝ²) : toC (lnrm d) = Complex.I * toC d := by
  apply Complex.ext <;> simp [lnrm, toC]

theorem int_eq_one_of_bounds {k : ℤ} (h1 : 0 < 2 * π * k) (h2 : 2 * π * k < 3 * π) : k = 1 := by
  have hpi := pi_pos
  have a1 : (0 : ℝ) < k := pos_of_mul_pos_right h1 (by positivity)
  have a2 : (k : ℝ) < 3 / 2 := by
    by_contra h
    push Not at h
    nlinarith
  have b1 : 0 < k := by exact_mod_cast a1
  have b2 : k < 2 := by
    have : (k : ℝ) < 2 := by linarith
    exact_mod_cast this
  omega

/-- Two winding numbers whose angle sums differ by a quantity in `(0, 3π)` differ by one. -/
theorem wind_add_one_of_sum {n : ℕ} {C : Fin n → Arc} (hC : IsClosedCyc C) (hg : AllGood C)
    {zp zm : ℝ²} (hp : zp ∉ supp C) (hm : zm ∉ supp C) {T : ℝ}
    (hsum : ∑ i, (C i).var zp = ∑ i, (C i).var zm + T) (h1 : 0 < T) (h2 : T < 3 * π) :
    wind C zp = wind C zm + 1 := by
  obtain ⟨kp, hkp⟩ := wind_int hC hg zp
  obtain ⟨km, hkm⟩ := wind_int hC hg zm
  rw [wind_of_notMem hp] at hkp
  rw [wind_of_notMem hm] at hkm
  have hpi := pi_pos
  have ep : ∑ i, (C i).var zp = 2 * π * kp := by
    rw [div_eq_iff (by positivity)] at hkp; linarith
  have em : ∑ i, (C i).var zm = 2 * π * km := by
    rw [div_eq_iff (by positivity)] at hkm; linarith
  rw [ep, em] at hsum
  have hk : kp - km = 1 := int_eq_one_of_bounds (by push_cast; linarith) (by push_cast; linarith)
  rw [wind_of_notMem hp, wind_of_notMem hm, hkp, hkm]
  have : (kp : ℝ) = km + 1 := by
    have : ((kp - km : ℤ) : ℝ) = 1 := by rw [hk]; simp
    push_cast at this; linarith
  rw [this]

namespace SegHyp

variable {n : ℕ} {Γ : ℝ → ℝ²} {C : Fin n → Arc} {i₀ : Fin n} {P Q : ℝ²}
  (H : SegHyp Γ C i₀ P Q)
include H

theorem d_ne : Q - P ≠ 0 := sub_ne_zero.2 H.ne.symm

theorem d_pos : 0 < ‖Q - P‖ := norm_pos_iff.2 H.d_ne

/-- A radius around the midpoint that no other arc enters. -/
theorem exists_r : ∃ r > 0, r ≤ ‖Q - P‖ / 2 ∧
    ∀ i, i ≠ i₀ → ∀ p ∈ (C i).img, r ≤ dist p (P + (1 / 2 : ℝ) • (Q - P)) := by
  set M := P + (1 / 2 : ℝ) • (Q - P)
  set K := ⋃ i ∈ {i | i ≠ i₀}, (C i).img
  have hK : IsCompact K := (Set.toFinite _).isCompact_biUnion fun i _ => Arc.isCompact_img (H.good i)
  have hMK : M ∉ K := by
    simp only [K, mem_iUnion]; rintro ⟨i, hi, hm⟩; exact H.mid i hi hm
  obtain ⟨r₀, hr₀, hb⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl M hMK
  refine ⟨min r₀ (‖Q - P‖ / 2), lt_min hr₀ (by linarith [H.d_pos]), min_le_right _ _,
    fun i hi p hp => ?_⟩
  by_contra hlt
  push Not at hlt
  have : p ∈ ball M r₀ := by rw [mem_ball]; exact hlt.trans_le (min_le_left _ _)
  exact hb this (mem_iUnion₂.2 ⟨i, hi, hp⟩)

/-- The signed area coordinate `d × (z − M)`. -/
def cr (P Q z : ℝ²) : ℝ :=
  (Q - P) 0 * (z 1 - (P + (1 / 2 : ℝ) • (Q - P)) 1) - (Q - P) 1 * (z 0 - (P + (1 / 2 : ℝ) • (Q - P)) 0)

omit H in
theorem cr_sidePt (P Q : ℝ²) (e : ℝ) : cr P Q (sidePt P Q e) = e * ‖Q - P‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [cr, sidePt, lnrm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
    sq_abs]
  simp; ring

omit H in
theorem dist_sidePt (P Q : ℝ²) (e : ℝ) :
    dist (sidePt P Q e) (P + (1 / 2 : ℝ) • (Q - P)) = |e| * ‖Q - P‖ := by
  rw [dist_eq_norm, sidePt, add_sub_cancel_left, norm_smul, norm_lnrm, Real.norm_eq_abs]

omit H in
/-- Points of a segment have `cr = 0`. -/
theorem cr_seg {z : ℝ²} (hz : z ∈ (Arc.seg P Q).img) : cr P Q z = 0 := by
  obtain ⟨s, -, rfl⟩ := hz
  simp only [cr, Arc.seg, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- Near the midpoint, a point is on the curve iff it is on the line of the segment. -/
theorem mem_iff_cr {r : ℝ} (hr : r ≤ ‖Q - P‖ / 2)
    (hfar : ∀ i, i ≠ i₀ → ∀ p ∈ (C i).img, r ≤ dist p (P + (1 / 2 : ℝ) • (Q - P)))
    {z : ℝ²} (hz : z ∈ ball (P + (1 / 2 : ℝ) • (Q - P)) r) :
    z ∈ range Γ ↔ cr P Q z = 0 := by
  rw [← H.supp_eq]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    by_cases hii : i = i₀
    · subst hii; rw [H.seg] at hi; exact cr_seg hi
    · exact absurd (hfar i hii z hi) (not_le.2 (mem_ball.1 hz))
  · intro h
    refine mem_iUnion.2 ⟨i₀, ?_⟩
    rw [H.seg]
    have hd2 := sq_add_sq_pos H.d_ne
    set d := Q - P
    set M := P + (1 / 2 : ℝ) • d
    set w := z - M
    set lam := (w 0 * d 0 + w 1 * d 1) / (d 0 ^ 2 + d 1 ^ 2)
    have hc : d 0 * w 1 = d 1 * w 0 := by
      have : cr P Q z = d 0 * w 1 - d 1 * w 0 := by simp [cr, w, M, d]
      linarith
    have hw : w = lam • d := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, lam]
        field_simp; linear_combination (-(d 1)) * hc
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, lam]
        field_simp; linear_combination (d 0) * hc
    have hlam : |lam| < 1 / 2 := by
      have h1 : ‖w‖ < r := by rw [← dist_eq_norm]; exact mem_ball.1 hz
      rw [hw, norm_smul, Real.norm_eq_abs] at h1
      have := H.d_pos
      by_contra hc'
      push Not at hc'
      nlinarith
    refine ⟨1 / 2 + lam, ?_, ?_⟩
    · show 1 / 2 + lam ∈ Icc (0 : ℝ) 1
      exact ⟨by linarith [neg_abs_le lam], by linarith [le_abs_self lam]⟩
    simp only [Arc.seg]
    have : z = M + w := by simp [w]
    rw [this, hw]
    simp only [M, d, add_smul]
    abel

/-- The two open half-discs at the midpoint. -/
def half (P Q : ℝ²) (r : ℝ) (σ : ℝ) : Set ℝ² :=
  ball (P + (1 / 2 : ℝ) • (Q - P)) r ∩ {z | 0 < σ * cr P Q z}

omit H in
theorem convex_half (P Q : ℝ²) (r σ : ℝ) : Convex ℝ (half P Q r σ) := by
  refine (convex_ball _ _).inter ?_
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  have e : cr P Q (a • x + b • y) = a * cr P Q x + b * cr P Q y := by
    simp only [cr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring
  rw [e]
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp at hab; subst hab; simpa using hy
  · nlinarith [mul_pos h hx, mul_nonneg hb hy.le]

/-- **The winding number jumps by one across the segment.** -/
theorem wind_jump {r : ℝ} (hr : r ≤ ‖Q - P‖ / 2)
    (hfar : ∀ i, i ≠ i₀ → ∀ p ∈ (C i).img, r ≤ dist p (P + (1 / 2 : ℝ) • (Q - P)))
    {e : ℝ} (he : 0 < e) (her : 3 * e * ‖Q - P‖ < r) :
    sidePt P Q e ∉ range Γ ∧ sidePt P Q (-e) ∉ range Γ ∧
      wind C (sidePt P Q e) = wind C (sidePt P Q (-e)) + 1 := by
  have hdp := H.d_pos
  set M := P + (1 / 2 : ℝ) • (Q - P)
  set zp := sidePt P Q e
  set zm := sidePt P Q (-e)
  have hzpb : zp ∈ ball M r := by
    rw [mem_ball, dist_sidePt, abs_of_pos he]; nlinarith
  have hzmb : zm ∈ ball M r := by
    rw [mem_ball, dist_sidePt, abs_neg, abs_of_pos he]; nlinarith
  have hzp : zp ∉ range Γ := by
    rw [H.mem_iff_cr hr hfar hzpb, cr_sidePt]; positivity
  have hzm : zm ∉ range Γ := by
    rw [H.mem_iff_cr hr hfar hzmb, cr_sidePt]
    have : 0 < e * ‖Q - P‖ ^ 2 := by positivity
    linarith
  refine ⟨hzp, hzm, ?_⟩
  have hzpS : zp ∉ supp C := H.supp_eq ▸ hzp
  have hzmS : zm ∉ supp C := H.supp_eq ▸ hzm
  -- the difference of the two side points
  have hdiff : zm - zp = (-(2 * e)) • lnrm (Q - P) := by
    simp only [zm, zp, sidePt]; rw [neg_smul, neg_smul, ← sub_eq_add_neg]
    rw [show (2 * e) • lnrm (Q - P) = e • lnrm (Q - P) + e • lnrm (Q - P) by rw [two_mul, add_smul]]
    abel
  have hnd : ‖zm - zp‖ = 2 * e * ‖Q - P‖ := by
    rw [hdiff, norm_smul, norm_lnrm, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  -- points far from the midpoint are far from `zm`
  have hfar' : ∀ p : ℝ², r ≤ dist p M → ‖zm - zp‖ < ‖p - zm‖ := by
    intro p hp
    have h1 : dist zm M = e * ‖Q - P‖ := by
      rw [dist_sidePt, abs_neg, abs_of_pos he]
    have := dist_triangle p zm M
    have e2 : ‖p - zm‖ = dist p zm := (dist_eq_norm _ _).symm
    rw [hnd, e2]
    linarith
  set F : ℝ² → ℝ := fun p => Complex.arg (toC (p - zp) / toC (p - zm))
  have hFbd : ∀ p : ℝ², r ≤ dist p M → |F p| ≤ π / 2 := by
    intro p hp
    have hpm : p - zm ≠ 0 := fun h0 => by
      have := hfar' p hp; rw [h0, norm_zero] at this; exact (norm_nonneg _).not_gt this
    rw [Complex.abs_arg_le_pi_div_two_iff]
    refine (re_pos_of_norm_sub_one_lt ?_).le
    have e1 : toC (p - zp) / toC (p - zm) - 1 = toC (zm - zp) / toC (p - zm) := by
      have : toC (p - zm) ≠ 0 := fun h => hpm (toC_eq_zero.1 h)
      field_simp; rw [toC_sub, toC_sub, toC_sub]; ring
    rw [e1, norm_div, norm_toC, norm_toC, div_lt_one (norm_pos_iff.2 hpm)]
    exact hfar' p hp
  -- the variation along the other arcs
  have hother : ∀ i, i ≠ i₀ → (C i).var zp = (C i).var zm + (F (C i).last - F (C i).first) := by
    intro i hi
    have hgi := H.good i
    have h := angleVar_close (f := fun t => (C i).γ t - zm) (g := fun t => (C i).γ t - zp) hgi.le
      ((C i).cont_sub hgi zm) ((C i).cont_sub hgi zp) fun t ht => by
        have := hfar' _ (hfar i hi _ (Arc.mem_img ht))
        rwa [show (C i).γ t - zp - ((C i).γ t - zm) = zm - zp by abel]
    simp only [Arc.var, Arc.last, Arc.first, F]
    exact h
  -- the variation along the segment
  have hP : r ≤ dist P M := by
    rw [dist_eq_norm, show P - M = (-(1 / 2 : ℝ)) • (Q - P) by simp only [M]; module, norm_smul,
      Real.norm_eq_abs]
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hQ : r ≤ dist Q M := by
    rw [dist_eq_norm, show Q - M = (1 / 2 : ℝ) • (Q - P) by simp only [M]; module, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hsegp : zp ∉ (Arc.seg P Q).img := fun h => hzpS (mem_iUnion.2 ⟨i₀, H.seg ▸ h⟩)
  have hsegm : zm ∉ (Arc.seg P Q).img := fun h => hzmS (mem_iUnion.2 ⟨i₀, H.seg ▸ h⟩)
  set Sp := Complex.arg (toC (Q - zp) / toC (P - zp))
  set Sm := Complex.arg (toC (Q - zm) / toC (P - zm))
  have hvp : (C i₀).var zp = Sp := by rw [H.seg]; exact var_seg hsegp
  have hvm : (C i₀).var zm = Sm := by rw [H.seg]; exact var_seg hsegm
  -- the sum
  have hsum : ∑ i, (C i).var zp = ∑ i, (C i).var zm + (Sp - Sm - F Q + F P) := by
    have h1 : ∀ i, (C i).var zp = (C i).var zm + (F (C i).last - F (C i).first) +
        (if i = i₀ then Sp - Sm - F Q + F P else 0) := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        rw [if_pos rfl, hvp, hvm, H.seg, Arc.seg_last, Arc.seg_first]; ring
      · rw [if_neg hi, hother i hi, add_zero]
    simp only [h1, Finset.sum_add_distrib, sum_last_sub_first H.closed F, add_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  -- the arguments along the segment
  set d := Q - P
  have he2 : e < 1 / 2 := by nlinarith
  have hratio : ∀ σ : ℝ, σ ^ 2 = 1 →
      (toC (Q - sidePt P Q (σ * e)) / toC (P - sidePt P Q (σ * e))).re < 0 ∧
      σ * (toC (Q - sidePt P Q (σ * e)) / toC (P - sidePt P Q (σ * e))).im > 0 := by
    intro σ hσ
    set D0 := Q 0 - P 0
    set D1 := Q 1 - P 1
    have hD : 0 < D0 ^ 2 + D1 ^ 2 := by simpa [D0, D1] using sq_add_sq_pos H.d_ne
    set z := sidePt P Q (σ * e)
    have z0 : z 0 = P 0 + D0 / 2 - σ * e * D1 := by
      simp only [z, sidePt, lnrm, D0, D1]; simp; ring
    have z1 : z 1 = P 1 + D1 / 2 + σ * e * D0 := by
      simp only [z, sidePt, lnrm, D0, D1]; simp; ring
    have hq0 : Q 0 = P 0 + D0 := by simp only [D0]; ring
    have hq1 : Q 1 = P 1 + D1 := by simp only [D1]; ring
    have hn : 0 < Complex.normSq (toC (P - z)) := by
      rw [Complex.normSq_apply]
      simp only [toC_re, toC_im, PiLp.sub_apply, z0, z1]
      nlinarith [sq_nonneg (σ * e)]
    rw [Complex.div_re, Complex.div_im]
    simp only [toC_re, toC_im, PiLp.sub_apply]
    rw [z0, z1, hq0, hq1]
    constructor
    · rw [← add_div]
      apply div_neg_of_neg_of_pos _ hn
      have e1 : (P 0 + D0 - (P 0 + D0 / 2 - σ * e * D1)) * (P 0 - (P 0 + D0 / 2 - σ * e * D1)) +
          (P 1 + D1 - (P 1 + D1 / 2 + σ * e * D0)) * (P 1 - (P 1 + D1 / 2 + σ * e * D0)) =
          ((σ * e) ^ 2 - 1 / 4) * (D0 ^ 2 + D1 ^ 2) := by ring
      rw [e1]
      have : (σ * e) ^ 2 < 1 / 4 := by rw [mul_pow, hσ, one_mul]; nlinarith
      nlinarith
    · rw [← sub_div, mul_div_assoc']
      apply div_pos _ hn
      have e1 : σ * ((P 1 + D1 - (P 1 + D1 / 2 + σ * e * D0)) * (P 0 - (P 0 + D0 / 2 - σ * e * D1)) -
          (P 0 + D0 - (P 0 + D0 / 2 - σ * e * D1)) * (P 1 - (P 1 + D1 / 2 + σ * e * D0))) =
          σ ^ 2 * e * (D0 ^ 2 + D1 ^ 2) := by ring
      rw [e1, hσ]
      positivity
  obtain ⟨hp1, hp2⟩ := hratio 1 (by norm_num)
  obtain ⟨hm1, hm2⟩ := hratio (-1) (by norm_num)
  simp only [one_mul] at hp1 hp2
  simp only [neg_one_mul, neg_pos] at hm1 hm2
  have hSp1 : π / 2 < Sp := by
    by_contra h; push Not at h
    rcases Complex.arg_le_pi_div_two_iff.1 h with h' | h'
    · linarith
    · linarith
  have hSp2 : Sp ≤ π := Complex.arg_le_pi _
  have hSm1 : Sm < -(π / 2) := by
    by_contra h; push Not at h
    rcases Complex.neg_pi_div_two_le_arg_iff.1 h with h' | h'
    · linarith
    · linarith
  have hSm2 : -π < Sm := Complex.neg_pi_lt_arg _
  have hFP := hFbd P hP
  have hFQ := hFbd Q hQ
  rw [abs_le] at hFP hFQ
  have hT1 : 0 < Sp - Sm - F Q + F P := by linarith
  have hT2 : Sp - Sm - F Q + F P < 3 * π := by linarith
  exact wind_add_one_of_sum H.closed H.good hzpS hzmS hsum hT1 hT2

end SegHyp

/-! ## Exactly two components -/

/-- **The conclusion of the Jordan curve theorem** for a closed set `J`: the union of the bounded
components of `ℝ² \ J` and the union of the unbounded ones are each a single component, open and
connected, the first bounded and the second unbounded, and `J` lies in the closure of each. -/
structure IsJordanSplit (J : Set ℝ²) : Prop where
  open_in : IsOpen (inside J)
  conn_in : IsConnected (inside J)
  bdd_in : IsBounded (inside J)
  open_out : IsOpen (outside J)
  conn_out : IsConnected (outside J)
  unbdd_out : ¬ IsBounded (outside J)
  comp_in : ∀ p ∈ inside J, connectedComponentIn Jᶜ p = inside J
  comp_out : ∀ p ∈ outside J, connectedComponentIn Jᶜ p = outside J
  cl_in : J ⊆ closure (inside J)
  cl_out : J ⊆ closure (outside J)

theorem compl_eq_inside_union_outside (J : Set ℝ²) : Jᶜ = inside J ∪ outside J := by
  ext p
  simp only [mem_compl_iff, mem_union, inside, outside, mem_ofPred_eq]
  tauto

theorem disjoint_inside_outside (J : Set ℝ²) : Disjoint (inside J) (outside J) :=
  Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.2

theorem inside_subset_compl (J : Set ℝ²) : inside J ⊆ Jᶜ := fun _ h => h.1
theorem outside_subset_compl (J : Set ℝ²) : outside J ⊆ Jᶜ := fun _ h => h.1

/-- Components that meet are equal. -/
theorem comp_eq_of_mem {F : Set ℝ²} {x y : ℝ²} (h : y ∈ connectedComponentIn F x) :
    connectedComponentIn F y = connectedComponentIn F x := (connectedComponentIn_eq h).symm

/-- If every component of `ℝ² \ J` is one of two distinct ones, a bounded and an unbounded one,
these are the inside and the outside. -/
theorem split_of_two {J : Set ℝ²} {zi zo : ℝ²} (_hzi : zi ∉ J) (_hzo : zo ∉ J)
    (hall : ∀ x ∉ J, connectedComponentIn Jᶜ x = connectedComponentIn Jᶜ zi ∨
      connectedComponentIn Jᶜ x = connectedComponentIn Jᶜ zo)
    (_hne : connectedComponentIn Jᶜ zi ≠ connectedComponentIn Jᶜ zo)
    (hb : IsBounded (connectedComponentIn Jᶜ zi)) (hu : ¬ IsBounded (connectedComponentIn Jᶜ zo)) :
    inside J = connectedComponentIn Jᶜ zi ∧ outside J = connectedComponentIn Jᶜ zo := by
  constructor
  · ext x
    constructor
    · rintro ⟨hx, hxb⟩
      rcases hall x hx with h | h
      · rw [← h]; exact mem_connectedComponentIn hx
      · rw [h] at hxb; exact absurd hxb hu
    · intro hx
      refine ⟨connectedComponentIn_subset _ _ hx, ?_⟩
      rw [comp_eq_of_mem hx]; exact hb
  · ext x
    constructor
    · rintro ⟨hx, hxb⟩
      rcases hall x hx with h | h
      · rw [h] at hxb; exact absurd hb hxb
      · rw [← h]; exact mem_connectedComponentIn hx
    · intro hx
      refine ⟨connectedComponentIn_subset _ _ hx, ?_⟩
      rw [comp_eq_of_mem hx]; exact hu

namespace SegHyp

variable {n : ℕ} {Γ : ℝ → ℝ²} {C : Fin n → Arc} {i₀ : Fin n} {P Q : ℝ²}
  (H : SegHyp Γ C i₀ P Q)
include H

/-- The winding number is constant on each component of the complement. -/
theorem wind_const {x y : ℝ²} (hx : x ∉ range Γ) (hy : y ∈ connectedComponentIn (range Γ)ᶜ x) :
    wind C y = wind C x := by
  have hS : (range Γ)ᶜ = (supp C)ᶜ := by rw [H.supp_eq]
  set W : ℝ² → ℤ := fun z => round (wind C z)
  have hWi : ∀ z ∉ range Γ, wind C z = W z := by
    intro z _
    obtain ⟨k, hk⟩ := wind_int H.closed H.good z
    simp only [W, hk, round_intCast]
  have hWc : ContinuousOn W (range Γ)ᶜ := by
    intro z hz
    have hzS : z ∉ supp C := by rw [H.supp_eq]; exact hz
    refine (ContinuousAt.congr (f := fun _ => W z) continuousAt_const ?_).continuousWithinAt
    filter_upwards [wind_eventually_eq H.closed H.good hzS] with z' h
    simp only [W, h.2]
  have hyJ : y ∉ range Γ := connectedComponentIn_subset _ _ hy
  rw [hWi y hyJ, hWi x hx]
  congr 1
  exact (isPreconnected_connectedComponentIn.constant (hWc.mono (connectedComponentIn_subset _ _))
    hy (mem_connectedComponentIn hx))

theorem mid_mem : P + (1 / 2 : ℝ) • (Q - P) ∈ range Γ := by
  rw [← H.supp_eq]
  refine mem_iUnion.2 ⟨i₀, ?_⟩
  rw [H.seg]
  exact ⟨1 / 2, (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩), rfl⟩

/-- **The Jordan curve theorem for a curve with a straight piece.** -/
theorem jordan :
    IsJordanSplit (range Γ) ∧ (∀ z ∈ outside (range Γ), wind C z = 0) ∧
      ((∀ z ∈ inside (range Γ), wind C z = 1) ∨ (∀ z ∈ inside (range Γ), wind C z = -1)) ∧
      ∃ ε > 0, ∀ e, 0 < e → e < ε → sidePt P Q e ∉ range Γ ∧ sidePt P Q (-e) ∉ range Γ ∧
        wind C (sidePt P Q e) = wind C (sidePt P Q (-e)) + 1 := by
  set J := range Γ
  have hJc : IsClosed J := H.jc.isClosed_range
  have hO : IsOpen Jᶜ := hJc.isOpen_compl
  have hdp := H.d_pos
  obtain ⟨r, hr0, hr, hfar⟩ := H.exists_r
  set M := P + (1 / 2 : ℝ) • (Q - P)
  set e₀ := r / (4 * ‖Q - P‖)
  have he₀ : 0 < e₀ := by positivity
  have he₀r : 3 * e₀ * ‖Q - P‖ < r := by
    simp only [e₀]; field_simp; linarith
  obtain ⟨hzp, hzm, hjump⟩ := H.wind_jump hr hfar he₀ he₀r
  set zp := sidePt P Q e₀
  set zm := sidePt P Q (-e₀)
  set Vp := connectedComponentIn Jᶜ zp
  set Vm := connectedComponentIn Jᶜ zm
  -- every component is `Vp` or `Vm`
  have hhalf : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ z ∈ half P Q r σ, z ∉ J := by
    intro σ hσ z hz hzJ
    rw [H.mem_iff_cr hr hfar hz.1] at hzJ
    have := hz.2; simp only [mem_ofPred_eq, hzJ, mul_zero, lt_irrefl] at this
  have hzp_half : zp ∈ half P Q r 1 := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_sidePt, abs_of_pos he₀]; nlinarith
    · show 0 < 1 * cr P Q zp
      rw [cr_sidePt, one_mul]; exact mul_pos he₀ (by positivity)
  have hzm_half : zm ∈ half P Q r (-1) := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_sidePt, abs_neg, abs_of_pos he₀]; nlinarith
    · show 0 < -1 * cr P Q zm
      rw [cr_sidePt]
      have : 0 < e₀ * ‖Q - P‖ ^ 2 := mul_pos he₀ (by positivity)
      linarith
  have hcomp : ∀ x ∉ J, connectedComponentIn Jᶜ x = Vp ∨ connectedComponentIn Jᶜ x = Vm := by
    intro x hx
    have hM := H.jc.subset_closure_comp hx H.mid_mem
    obtain ⟨z, hz2, hz1⟩ := mem_closure_iff.1 hM _ isOpen_ball (mem_ball_self hr0)
    have hzJ : z ∈ Jᶜ := connectedComponentIn_subset _ _ hz1
    have hcr : cr P Q z ≠ 0 := fun h => hzJ ((H.mem_iff_cr hr hfar hz2).2 h)
    rcases lt_or_gt_of_ne hcr with hneg | hpos
    · right
      have hzh : z ∈ half P Q r (-1) := ⟨hz2, by simp only [mem_ofPred_eq]; linarith⟩
      have hsub := (convex_half P Q r (-1)).isPreconnected.subset_connectedComponentIn hzh
        (fun w hw => hhalf (-1) (Or.inr rfl) w hw)
      exact (comp_eq_of_mem hz1).symm.trans (comp_eq_of_mem (hsub hzm_half)).symm
    · left
      have hzh : z ∈ half P Q r 1 := ⟨hz2, by simp only [mem_ofPred_eq]; linarith⟩
      have hsub := (convex_half P Q r 1).isPreconnected.subset_connectedComponentIn hzh
        (fun w hw => hhalf 1 (Or.inl rfl) w hw)
      exact (comp_eq_of_mem hz1).symm.trans (comp_eq_of_mem (hsub hzp_half)).symm
  -- `Vp` and `Vm` are disjoint
  have hdisj : Disjoint Vp Vm := by
    refine Set.disjoint_left.2 fun z hz1 hz2 => ?_
    have h1 := H.wind_const hzp hz1
    have h2 := H.wind_const hzm hz2
    rw [h1] at h2
    linarith
  -- the outer component
  obtain ⟨R, hR⟩ := exists_outSquare_disjoint H.jc.isCompact_range.isBounded
  have hRJ : outSquare R ⊆ Jᶜ := fun p hp hpJ => Set.disjoint_left.1 hR hpJ hp
  set zf : ℝ² := !₂[-|R| - 1, 0]
  have hzf : zf ∈ outSquare R := Or.inl (Or.inl (Or.inr (by
    show zf 0 < -R; simp only [zf]; simp; linarith [le_abs_self R])))
  set Vo := connectedComponentIn Jᶜ zf
  have hVo : outSquare R ⊆ Vo :=
    (isPreconnected_outSquare R).subset_connectedComponentIn hzf hRJ
  have hwf : wind C zf = 0 := by
    refine wind_eq_zero_of_half H.closed H.good π fun p hp => ?_
    rw [H.supp_eq] at hp
    have hp0 : -R ≤ p 0 := by
      by_contra h; push Not at h
      exact Set.disjoint_left.1 hR hp (Or.inl (Or.inl (Or.inr h)))
    have : ⟪p - zf, u π⟫ = -(p 0 - zf 0) := by simp [inner_eq, u]
    rw [this]; simp only [zf]; simp; linarith [le_abs_self R]
  have hzfJ : zf ∉ J := hRJ hzf
  -- the inner component
  have hbound : ∀ z₀, z₀ ∉ J → connectedComponentIn Jᶜ z₀ ≠ Vo →
      IsBounded (connectedComponentIn Jᶜ z₀) := by
    intro z₀ _ hne
    apply isBounded_of_disjoint_outSquare (R := R)
    refine Set.disjoint_left.2 fun z hz hzo => hne ?_
    exact (comp_eq_of_mem hz).symm.trans (comp_eq_of_mem (hVo hzo))
  have hunb : ¬ IsBounded Vo := not_isBounded_of_outSquare_subset hVo
  have hpm : Vp ≠ Vm := fun h => Set.disjoint_left.1 hdisj (mem_connectedComponentIn hzp)
    (h ▸ mem_connectedComponentIn hzp)
  have hwo : ∀ z ∈ Vo, wind C z = 0 := fun z hz => (H.wind_const hzfJ hz).trans hwf
  have hε : ∃ ε > 0, ∀ e, 0 < e → e < ε → sidePt P Q e ∉ range Γ ∧ sidePt P Q (-e) ∉ range Γ ∧
      wind C (sidePt P Q e) = wind C (sidePt P Q (-e)) + 1 := by
    refine ⟨r / (3 * ‖Q - P‖), by positivity, fun e he hlt => H.wind_jump hr hfar he ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hlt; linarith
  have fin : ∀ zi, zi ∉ J → (∀ x ∉ J, connectedComponentIn Jᶜ x = connectedComponentIn Jᶜ zi ∨
      connectedComponentIn Jᶜ x = Vo) → connectedComponentIn Jᶜ zi ≠ Vo →
      (∀ z ∈ connectedComponentIn Jᶜ zi, wind C z = 1) ∨
        (∀ z ∈ connectedComponentIn Jᶜ zi, wind C z = -1) →
      IsJordanSplit J ∧ (∀ z ∈ outside J, wind C z = 0) ∧
        ((∀ z ∈ inside J, wind C z = 1) ∨ (∀ z ∈ inside J, wind C z = -1)) := by
    intro zi hzi hall hne hw
    have hb := hbound zi hzi hne
    obtain ⟨hin, hout⟩ := split_of_two hzi hzfJ hall hne hb hunb
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hin]; exact hO.connectedComponentIn
    · rw [hin]; exact isConnected_connectedComponentIn_iff.2 hzi
    · rw [hin]; exact hb
    · rw [hout]; exact hO.connectedComponentIn
    · rw [hout]; exact isConnected_connectedComponentIn_iff.2 hzfJ
    · rw [hout]; exact hunb
    · intro p hp; rw [hin] at hp ⊢; exact comp_eq_of_mem hp
    · intro p hp; rw [hout] at hp ⊢; exact comp_eq_of_mem hp
    · rw [hin]; exact H.jc.subset_closure_comp hzi
    · rw [hout]; exact H.jc.subset_closure_comp hzfJ
    · rw [hout]; exact hwo
    · rw [hin]; exact hw
  rcases hcomp zf hzfJ with h | h
  · -- the outer component is `Vp`
    refine (fun hf => ⟨hf.1, hf.2.1, hf.2.2, hε⟩) (fin zm hzm (fun x hx => ?_)
      (fun e => hpm (e.trans h).symm) (Or.inr fun z hz => ?_))
    · rcases hcomp x hx with h' | h'
      · right; rw [h', ← h]
      · left; exact h'
    · have h1 : wind C zp = 0 := hwo zp (by
        change zp ∈ connectedComponentIn Jᶜ zf; rw [h]; exact mem_connectedComponentIn hzp)
      rw [H.wind_const hzm hz]; linarith
  · -- the outer component is `Vm`
    refine (fun hf => ⟨hf.1, hf.2.1, hf.2.2, hε⟩) (fin zp hzp (fun x hx => ?_)
      (fun e => hpm (e.trans h)) (Or.inl fun z hz => ?_))
    · rcases hcomp x hx with h' | h'
      · left; exact h'
      · right; rw [h', ← h]
    · have h1 : wind C zm = 0 := hwo zm (by
        change zm ∈ connectedComponentIn Jᶜ zf; rw [h]; exact mem_connectedComponentIn hzm)
      rw [H.wind_const hzp hz]; linarith

end SegHyp

end AngledSofa.Jordan
