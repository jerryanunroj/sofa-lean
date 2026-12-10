import Mathlib

/-!
# The topological skeleton of Theorem 10.5.1 and Proposition 10.5.2

Appendix A proves existence and uniqueness of the cuts at a fixed angle by the following
argument (Sections A.2.1 and A.3, and the proof of Theorem 10.5.1 and Proposition 10.5.2).
Write `H = θ / 2` and let `N`, `T` be the two rotated residuals of Section 10.5 on the
triangle `0 ≤ φ ≤ ψ ≤ H`.

* Steps 3 and 4 of Section A.2.1: for fixed `ψ`, `T` decreases strictly in `φ`, with
  `T(0, ψ) > 0 > T(ψ, ψ)`.  Hence `{T = 0}` is the graph of a function `Φ` with
  `0 < Φ(ψ) < ψ`.
* Lemma A.1.2: `N` is negative at the origin.
* Section A.3, "The sign at the boundary": `N > 0` where the graph meets `φ + ψ = H`.
* Step 5 of Section A.2.1 (Lemma A.2.1): every zero of `N` on the graph is an upward
  crossing.

This file proves, for arbitrary functions `N` and `T`, that these properties (together with
the continuity of `N` and `T` on the triangle without its corner `(H, H)`) imply that
`N = T = 0` has exactly one solution in the open triangle `0 < φ < ψ < H`.  It contains no
sofa-specific mathematics.
-/

namespace AngledSofa.FivePhase.Skeleton

open Set Metric Topology

/-- **At most one zero.** A function continuous on an open interval, all of whose zeros are
upward crossings, has at most one zero there. -/
theorem zero_unique_of_crossing {h : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn h (Ioo a b))
    (hX : ∀ z ∈ Ioo a b, h z = 0 →
      ∃ δ > 0, (∀ x ∈ Ioo (z - δ) z, h x < 0) ∧ ∀ x ∈ Ioo z (z + δ), 0 < h x)
    {z₁ z₂ : ℝ} (h₁ : z₁ ∈ Ioo a b) (h₂ : z₂ ∈ Ioo a b) (e₁ : h z₁ = 0) (e₂ : h z₂ = 0) :
    z₁ = z₂ := by
  wlog hlt : z₁ < z₂ generalizing z₁ z₂
  · rcases lt_trichotomy z₁ z₂ with h | h | h
    · exact this h₁ h₂ e₁ e₂ h
    · exact h
    · exact (this h₂ h₁ e₂ e₁ h).symm
  exfalso
  obtain ⟨δ₂, hδ₂, hl, -⟩ := hX z₂ h₂ e₂
  set q := max z₁ (z₂ - δ₂) / 2 + z₂ / 2 with hq_def
  have hm1 : z₁ ≤ max z₁ (z₂ - δ₂) := le_max_left _ _
  have hm2 : z₂ - δ₂ ≤ max z₁ (z₂ - δ₂) := le_max_right _ _
  have hm3 : max z₁ (z₂ - δ₂) < z₂ := max_lt hlt (by linarith)
  have hq1 : z₁ < q := by rw [hq_def]; linarith
  have hq2 : z₂ - δ₂ < q := by rw [hq_def]; linarith
  have hq3 : q < z₂ := by rw [hq_def]; linarith
  have hqneg : h q < 0 := hl q ⟨hq2, hq3⟩
  have hsub : Icc z₁ q ⊆ Ioo a b := Icc_subset_Ioo h₁.1 (by linarith [h₂.2])
  have hcI : ContinuousOn h (Icc z₁ q) := hc.mono hsub
  set Z := Icc z₁ q ∩ h ⁻¹' {0} with hZ_def
  have hZc : IsClosed Z := hcI.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZne : Z.Nonempty := ⟨z₁, left_mem_Icc.2 hq1.le, e₁⟩
  have hZb : BddAbove Z := ⟨q, fun x hx => hx.1.2⟩
  set r := sSup Z with hr_def
  have hr : r ∈ Z := hZc.csSup_mem hZne hZb
  have hr0 : h r = 0 := hr.2
  have hrq : r < q := by
    refine lt_of_le_of_ne hr.1.2 fun e => ?_
    rw [e] at hr0
    linarith
  obtain ⟨δ, hδ, -, hrr⟩ := hX r (hsub hr.1) hr0
  set x := r + min δ (q - r) / 2 with hx_def
  have hmin1 : min δ (q - r) ≤ δ := min_le_left _ _
  have hmin2 : min δ (q - r) ≤ q - r := min_le_right _ _
  have hmin0 : 0 < min δ (q - r) := lt_min hδ (by linarith)
  have hxpos : 0 < h x := hrr x ⟨by rw [hx_def]; linarith, by rw [hx_def]; linarith⟩
  have hxq : x ≤ q := by rw [hx_def]; linarith
  have hrx : r < x := by rw [hx_def]; linarith
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hxq
    (hcI.mono (Icc_subset_Icc (by linarith [hr.1.1]) le_rfl)) ⟨hqneg.le, hxpos.le⟩
  have hyZ : y ∈ Z := ⟨⟨by linarith [hr.1.1, hy.1], hy.2⟩, hy0⟩
  have : y ≤ r := le_csSup hZb hyZ
  linarith [hy.1]

/-- The closed triangle `0 ≤ φ ≤ ψ ≤ H` without its corner `(H, H)`. -/
def tri (H : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ H ∧ p.1 < H}

theorem eps_of_continuousOn {F : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hF : ContinuousOn F D)
    {p₀ : ℝ × ℝ} (hp : p₀ ∈ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ D, |p.1 - p₀.1| < δ → |p.2 - p₀.2| < δ → |F p - F p₀| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp (hF p₀ hp) ε hε
  refine ⟨δ, hδ, fun p hpD h1 h2 => ?_⟩
  have hd : dist p p₀ < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h1 h2
  have := h hpD hd
  rwa [Real.dist_eq] at this

section Main

variable {H : ℝ} {N T : ℝ → ℝ → ℝ}

/-- The hypotheses of the skeleton argument. -/
structure Hyp (H : ℝ) (N T : ℝ → ℝ → ℝ) : Prop where
  pos : 0 < H
  contN : ContinuousOn (fun p : ℝ × ℝ => N p.1 p.2) (tri H)
  contT : ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (tri H)
  /-- Step 3 of Section A.2.1. -/
  anti : ∀ ψ, 0 < ψ → ψ < H → StrictAntiOn (fun φ => T φ ψ) (Icc 0 ψ)
  /-- Step 4 of Section A.2.1, the diagonal (A.6). -/
  diag : ∀ ψ, 0 < ψ → ψ < H → T ψ ψ < 0
  /-- Step 4 of Section A.2.1, the edge `φ = 0`. -/
  edge : ∀ ψ, 0 < ψ → ψ ≤ H → 0 < T 0 ψ
  /-- Lemma A.1.2: `N₁(θ) < 0`. -/
  origin : N 0 0 < 0
  /-- Section A.3, the sign at the boundary. -/
  boundary : ∀ φ ψ, 0 < φ → φ < ψ → φ + ψ = H → T φ ψ = 0 → 0 < N φ ψ
  /-- Step 5 of Section A.2.1: every zero is an upward crossing. -/
  crossing : ∀ φ₀ ψ₀, 0 < φ₀ → φ₀ < ψ₀ → ψ₀ < H → T φ₀ ψ₀ = 0 → N φ₀ ψ₀ = 0 →
    ∃ ε > 0, ∀ φ ψ, 0 < φ → φ < ψ → ψ < H → |φ - φ₀| < ε → |ψ - ψ₀| < ε → T φ ψ = 0 →
      (ψ < ψ₀ → N φ ψ < 0) ∧ (ψ₀ < ψ → 0 < N φ ψ)

variable (hyp : Hyp H N T)
include hyp

theorem contT_slice {ψ : ℝ} (hψ : ψ < H) : ContinuousOn (fun φ => T φ ψ) (Icc 0 ψ) := by
  refine hyp.contT.comp (continuous_id.prodMk continuous_const).continuousOn fun φ hφ => ?_
  exact ⟨hφ.1, hφ.2, hψ.le, show φ < H by linarith [hφ.2]⟩

/-- The graph of `T = 0` exists. -/
theorem exists_root {ψ : ℝ} (h₀ : 0 < ψ) (h₁ : ψ < H) : ∃ φ, φ ∈ Ioo 0 ψ ∧ T φ ψ = 0 := by
  obtain ⟨φ, hφ, e⟩ := intermediate_value_Icc' h₀.le (contT_slice hyp h₁)
    ⟨(hyp.diag ψ h₀ h₁).le, (hyp.edge ψ h₀ h₁.le).le⟩
  replace e : T φ ψ = 0 := e
  refine ⟨φ, ⟨lt_of_le_of_ne hφ.1 ?_, lt_of_le_of_ne hφ.2 ?_⟩, e⟩
  · rintro rfl; have := hyp.edge ψ h₀ h₁.le; linarith
  · rintro rfl; have := hyp.diag φ h₀ h₁; linarith

/-- The graph is unique. -/
theorem root_unique {ψ φ₁ φ₂ : ℝ} (h₀ : 0 < ψ) (h₁ : ψ < H) (hφ₁ : φ₁ ∈ Icc 0 ψ)
    (hφ₂ : φ₂ ∈ Icc 0 ψ) (e₁ : T φ₁ ψ = 0) (e₂ : T φ₂ ψ = 0) : φ₁ = φ₂ :=
  (hyp.anti ψ h₀ h₁).injOn hφ₁ hφ₂ (show T φ₁ ψ = T φ₂ ψ by rw [e₁, e₂])

/-- `Φ(ψ)`: the root of `T(·, ψ)`. -/
noncomputable def Φ (T : ℝ → ℝ → ℝ) (ψ : ℝ) : ℝ :=
  Classical.epsilon fun φ => φ ∈ Ioo 0 ψ ∧ T φ ψ = 0

omit hyp in
theorem Φ_def (ψ : ℝ) : Φ T ψ = Classical.epsilon fun φ => φ ∈ Ioo 0 ψ ∧ T φ ψ = 0 := rfl

theorem Φ_spec {ψ : ℝ} (h₀ : 0 < ψ) (h₁ : ψ < H) : Φ T ψ ∈ Ioo 0 ψ ∧ T (Φ T ψ) ψ = 0 :=
  Classical.epsilon_spec (exists_root hyp h₀ h₁)

theorem eq_Φ {ψ φ : ℝ} (h₀ : 0 < ψ) (h₁ : ψ < H) (hφ : φ ∈ Icc 0 ψ) (e : T φ ψ = 0) :
    φ = Φ T ψ :=
  root_unique hyp h₀ h₁ hφ (Ioo_subset_Icc_self (Φ_spec hyp h₀ h₁).1) e (Φ_spec hyp h₀ h₁).2

theorem mem_tri_Φ {ψ : ℝ} (h₀ : 0 < ψ) (h₁ : ψ < H) : (Φ T ψ, ψ) ∈ tri H := by
  have := (Φ_spec hyp h₀ h₁).1
  exact ⟨this.1.le, this.2.le, h₁.le, by linarith [this.2]⟩

/-- **`Φ` is continuous** (implicit function of a strictly monotone continuous family). -/
theorem continuousOn_Φ : ContinuousOn (Φ T) (Ioo 0 H) := by
  intro ψ₀ hψ₀
  refine (Metric.continuousAt_iff.mpr fun ε hε => ?_).continuousWithinAt
  obtain ⟨⟨hφ0, hφψ⟩, hT0⟩ := Φ_spec hyp hψ₀.1 hψ₀.2
  set φ₀ := Φ T ψ₀
  set e := min ε (min φ₀ (ψ₀ - φ₀)) / 2 with he_def
  have he1 : min ε (min φ₀ (ψ₀ - φ₀)) ≤ ε := min_le_left _ _
  have he2 : min ε (min φ₀ (ψ₀ - φ₀)) ≤ φ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : min ε (min φ₀ (ψ₀ - φ₀)) ≤ ψ₀ - φ₀ := (min_le_right _ _).trans (min_le_right _ _)
  have he0 : 0 < min ε (min φ₀ (ψ₀ - φ₀)) := lt_min hε (lt_min hφ0 (by linarith))
  have hea : 0 < φ₀ - e := by rw [he_def]; linarith
  have heb : φ₀ + e < ψ₀ := by rw [he_def]; linarith
  have hee : e < ε := by rw [he_def]; linarith
  have he : 0 < e := by rw [he_def]; linarith
  have hanti := hyp.anti ψ₀ hψ₀.1 hψ₀.2
  have hTa : 0 < T (φ₀ - e) ψ₀ := by
    have := hanti ⟨hea.le, by linarith⟩ ⟨hφ0.le, hφψ.le⟩ (by linarith : φ₀ - e < φ₀)
    simp only at this; linarith
  have hTb : T (φ₀ + e) ψ₀ < 0 := by
    have := hanti ⟨hφ0.le, hφψ.le⟩ ⟨by linarith, heb.le⟩ (by linarith : φ₀ < φ₀ + e)
    simp only at this; linarith
  have hmemA : (φ₀ - e, ψ₀) ∈ tri H := ⟨hea.le, by linarith, hψ₀.2.le, by linarith [hψ₀.2]⟩
  have hmemB : (φ₀ + e, ψ₀) ∈ tri H := ⟨by linarith, heb.le, hψ₀.2.le, by linarith [hψ₀.2]⟩
  obtain ⟨δa, hδa, ha⟩ := eps_of_continuousOn hyp.contT hmemA hTa
  obtain ⟨δb, hδb, hb⟩ := eps_of_continuousOn hyp.contT hmemB (neg_pos.mpr hTb)
  refine ⟨min (min δa δb) (min (ψ₀ - (φ₀ + e)) (H - ψ₀)),
    lt_min (lt_min hδa hδb) (lt_min (by linarith) (by linarith [hψ₀.2])), fun {ψ} hψ => ?_⟩
  rw [Real.dist_eq] at hψ ⊢
  have hψ1 : |ψ - ψ₀| < δa := hψ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hψ2 : |ψ - ψ₀| < δb := hψ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hψ3 : |ψ - ψ₀| < ψ₀ - (φ₀ + e) :=
    hψ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hψ4 : |ψ - ψ₀| < H - ψ₀ := hψ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hl3, hr3⟩ := abs_lt.mp hψ3
  obtain ⟨hl4, hr4⟩ := abs_lt.mp hψ4
  have hψpos : 0 < ψ := by linarith
  have hψH : ψ < H := by linarith
  have hA : 0 < T (φ₀ - e) ψ := by
    have := ha (φ₀ - e, ψ) ⟨hea.le, by linarith, hψH.le, by linarith⟩ (by simp; positivity) hψ1
    simp only at this
    linarith [(abs_lt.mp this).1]
  have hB : T (φ₀ + e) ψ < 0 := by
    have := hb (φ₀ + e, ψ) ⟨by linarith, by linarith, hψH.le, by linarith⟩ (by simp; positivity)
      hψ2
    simp only at this
    linarith [(abs_lt.mp this).2]
  obtain ⟨⟨hΦ0, hΦψ⟩, hTΦ⟩ := Φ_spec hyp hψpos hψH
  have hanti' := hyp.anti ψ hψpos hψH
  have h1 : φ₀ - e < Φ T ψ := by
    by_contra hn
    push Not at hn
    rcases hn.lt_or_eq with hlt | heq
    · have := hanti' ⟨hΦ0.le, hΦψ.le⟩ ⟨hea.le, by linarith⟩ hlt
      simp only at this; linarith
    · rw [heq] at hTΦ; linarith
  have h2 : Φ T ψ < φ₀ + e := by
    by_contra hn
    push Not at hn
    rcases hn.lt_or_eq with hlt | heq
    · have := hanti' ⟨by linarith, by linarith⟩ ⟨hΦ0.le, hΦψ.le⟩ hlt
      simp only at this; linarith
    · rw [← heq] at hTΦ; linarith
  rw [abs_lt]
  constructor <;> linarith

theorem continuousOn_graph : ContinuousOn (fun ψ => (Φ T ψ, ψ)) (Ioo 0 H) :=
  (continuousOn_Φ hyp).prodMk continuousOn_id

/-- `h(ψ) = N(Φ(ψ), ψ)` is continuous. -/
theorem continuousOn_hN : ContinuousOn (fun ψ => N (Φ T ψ) ψ) (Ioo 0 H) :=
  hyp.contN.comp (continuousOn_graph hyp) fun _ hψ => mem_tri_Φ hyp hψ.1 hψ.2

/-- Near the origin `N < 0` on the graph. -/
theorem exists_neg : ∃ a, 0 < a ∧ a < H ∧ ∀ ψ, 0 < ψ → ψ ≤ a → N (Φ T ψ) ψ < 0 := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ tri H := ⟨le_rfl, le_rfl, hyp.pos.le, hyp.pos⟩
  obtain ⟨δ, hδ, hd⟩ := eps_of_continuousOn hyp.contN h0 (neg_pos.mpr hyp.origin)
  have hm0 : 0 < min δ H := lt_min hδ hyp.pos
  refine ⟨min δ H / 2, by linarith, by linarith [min_le_right δ H, hyp.pos],
    fun ψ hψ hψa => ?_⟩
  have hmin1 := min_le_left δ H
  have hmin2 := min_le_right δ H
  have hψH : ψ < H := by linarith
  obtain ⟨⟨hΦ0, hΦψ⟩, -⟩ := Φ_spec hyp hψ hψH
  have := hd _ (mem_tri_Φ hyp hψ hψH)
    (by simp only [sub_zero, abs_of_pos hΦ0]; linarith)
    (by simp only [sub_zero, abs_of_pos hψ]; linarith)
  simp only at this
  linarith [(abs_lt.mp this).2]

/-- The graph meets `φ + ψ = H` (Section A.3). -/
theorem exists_boundary : ∃ ψ₁, 0 < ψ₁ ∧ ψ₁ < H ∧ Φ T ψ₁ + ψ₁ = H := by
  have hH := hyp.pos
  have hp : ((0 : ℝ), H) ∈ tri H := ⟨le_rfl, hH.le, le_rfl, hH⟩
  obtain ⟨δ, hδ, hd⟩ := eps_of_continuousOn hyp.contT hp (hyp.edge H hH le_rfl)
  set ψb := H - min δ H / 2 with hψb
  have hmin1 := min_le_left δ H
  have hmin2 := min_le_right δ H
  have hmin0 : 0 < min δ H := lt_min hδ hH
  have hψb0 : 0 < ψb := by rw [hψb]; linarith
  have hψbH : ψb < H := by rw [hψb]; linarith
  obtain ⟨⟨hΦ0, hΦψ⟩, hTΦ⟩ := Φ_spec hyp hψb0 hψbH
  have hΦb : δ ≤ Φ T ψb := by
    by_contra hn
    push Not at hn
    have := hd _ (mem_tri_Φ hyp hψb0 hψbH) (by simp only [sub_zero, abs_of_pos hΦ0]; exact hn)
      (by simp only; rw [abs_lt]; constructor <;> rw [hψb] <;> linarith)
    simp only at this
    rw [hTΦ] at this
    linarith [(abs_lt.mp this).1]
  have hψa0 : 0 < H / 4 := by linarith
  have hψaH : H / 4 < H := by linarith
  have hΦa := (Φ_spec hyp hψa0 hψaH).1
  have hab : H / 4 ≤ ψb := by rw [hψb]; linarith
  have hcont : ContinuousOn (fun ψ => Φ T ψ + ψ) (Icc (H / 4) ψb) :=
    ((continuousOn_Φ hyp).add continuousOn_id).mono (Icc_subset_Ioo hψa0 hψbH)
  obtain ⟨ψ₁, hψ₁, e⟩ := intermediate_value_Icc hab hcont
    ⟨show Φ T (H / 4) + H / 4 ≤ H by linarith [hΦa.2],
      show H ≤ Φ T ψb + ψb by linarith⟩
  exact ⟨ψ₁, by linarith [hψ₁.1], by linarith [hψ₁.2], e⟩

/-- Every zero of `h` is an upward crossing. -/
theorem crossing_hN : ∀ z ∈ Ioo 0 H, N (Φ T z) z = 0 →
    ∃ δ > 0, (∀ x ∈ Ioo (z - δ) z, N (Φ T x) x < 0) ∧ ∀ x ∈ Ioo z (z + δ), 0 < N (Φ T x) x := by
  intro z hz hNz
  obtain ⟨⟨hΦ0, hΦz⟩, hTz⟩ := Φ_spec hyp hz.1 hz.2
  obtain ⟨ε, hε, hX⟩ := hyp.crossing _ _ hΦ0 hΦz hz.2 hTz hNz
  obtain ⟨δ₁, hδ₁, hc⟩ := Metric.continuousAt_iff.mp
    ((continuousOn_Φ hyp).continuousAt (Ioo_mem_nhds hz.1 hz.2)) ε hε
  refine ⟨min (min δ₁ ε) (min z (H - z)),
    lt_min (lt_min hδ₁ hε) (lt_min hz.1 (by linarith [hz.2])), ?_, ?_⟩ <;>
  · intro x hx
    have hm1 := min_le_left (min δ₁ ε) (min z (H - z))
    have hm2 := min_le_right (min δ₁ ε) (min z (H - z))
    have hm3 := min_le_left δ₁ ε
    have hm4 := min_le_right δ₁ ε
    have hm5 := min_le_left z (H - z)
    have hm6 := min_le_right z (H - z)
    have hx0 : 0 < x := by linarith [hx.1, hx.2]
    have hxH : x < H := by linarith [hx.1, hx.2]
    have hxd : |x - z| < δ₁ := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have hxe : |x - z| < ε := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have hΦd : |Φ T x - Φ T z| < ε := by
      have := hc (by rw [Real.dist_eq]; exact hxd); rwa [Real.dist_eq] at this
    obtain ⟨⟨hΦx0, hΦx⟩, hTx⟩ := Φ_spec hyp hx0 hxH
    have := hX _ _ hΦx0 hΦx hxH hΦd hxe hTx
    first
    | exact this.1 hx.2
    | exact this.2 hx.1

/-- **The skeleton of Theorem 10.5.1 and Proposition 10.5.2**: the cut equations `N = T = 0`
have exactly one solution in the open triangle. -/
theorem existsUnique :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < H ∧ N p.1 p.2 = 0 ∧ T p.1 p.2 = 0 := by
  obtain ⟨a, ha0, haH, hneg⟩ := exists_neg hyp
  obtain ⟨ψ₁, hψ₁0, hψ₁H, hsum⟩ := exists_boundary hyp
  obtain ⟨⟨hΦ10, hΦ1⟩, hT1⟩ := Φ_spec hyp hψ₁0 hψ₁H
  have hpos : 0 < N (Φ T ψ₁) ψ₁ := hyp.boundary _ _ hΦ10 hΦ1 hsum hT1
  have hapsi : a < ψ₁ := by
    by_contra hn
    push Not at hn
    linarith [hneg ψ₁ hψ₁0 hn]
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hapsi.le
    ((continuousOn_hN hyp).mono (Icc_subset_Ioo ha0 hψ₁H)) ⟨(hneg a ha0 le_rfl).le, hpos.le⟩
  have hzI : z ∈ Ioo 0 H := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨⟨hΦz0, hΦz⟩, hTz⟩ := Φ_spec hyp hzI.1 hzI.2
  refine ⟨(Φ T z, z), ⟨hΦz0, hΦz, hzI.2, hz0, hTz⟩, ?_⟩
  rintro ⟨φ, ψ⟩ ⟨hφ0, hφψ, hψH, hN, hT⟩
  have hψ0 : 0 < ψ := hφ0.trans hφψ
  have hφΦ : φ = Φ T ψ := eq_Φ hyp hψ0 hψH ⟨hφ0.le, hφψ.le⟩ hT
  have hN' : N (Φ T ψ) ψ = 0 := by rw [← hφΦ]; exact hN
  have := zero_unique_of_crossing (continuousOn_hN hyp) (crossing_hN hyp) ⟨hψ0, hψH⟩ hzI hN' hz0
  subst this
  rw [hφΦ]

end Main

end AngledSofa.FivePhase.Skeleton
