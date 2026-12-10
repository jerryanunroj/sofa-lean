import SofaProof.Paper.Ch13_P1335G2
import SofaProof.Paper.JordanConvex

/-!
# Proposition 13.3.5 as printed: the niche `N` and the wedges

Under the printed hypotheses (`HypP`), let `N = insideOf (Σ ∪ b)` be the interior of the Jordan
curve `Σ ∪ b` (the union of the bounded components of its complement).  From the Jordan curve
theorem for `Σ ∪ b` (`Ch13_P1335G2.lean`):

* `N` is a nonempty connected component of `ℝ² \ (Σ ∪ b)`, open, connected and bounded; the
  lower half-plane and the complement of the cap `K` lie in the unbounded component, so
  `N ⊂ int K`; the winding number of the cycle `Σ ∪ b` is `1` on `N` (`HypP.wind_N`);
* `N` lies just above every point of the open base `b°` (`HypP.halfDisc`), because the winding
  number jumps by one across the base.

Then the argument "Which side of the arc?" of the proof of Proposition 13.3.5: the open set
`O = N ∪ b° ∪ ((E_D(0)₁, E_B(θ)₁) × (-∞, 0))` (`sbO`) has `O ∩ {y ≥ 0} = N ∪ b°`, and a point
of an open wedge above the floor that is a limit of points of `O` is in `O` (by (N2)); the
phase-I wedges reach the floor in `b°`, the core wedges are linked through a continuous family
of interior points starting at the phase-I wedge `W(φ)`, and the last phase is the mirror image
of the first.  Hence every open wedge `W(t)`, `t ∈ [0, θ]`, meets the closed upper half-plane
only inside `N ∪ b°` (`HypP.wedge_N`), and `S = K \ (N ∪ b°) ⊆ G_θ` (`HypP.sofaJ_subset`).
-/

noncomputable section

namespace AngledSofa.Ch13.P1335

open Real Set Filter Topology MeasureTheory FiveSofa ObtuseMono Bornology Metric
open AngledSofa.Wind

set_option linter.unusedSectionVars false

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The open box below the base. -/
def sbBox (θ : ℝ) (f : ℝ → ℝ) : Set E2 :=
  {q | ED1 θ f 0 < q 0 ∧ q 0 < EB1 θ f θ ∧ q 1 < 0}

/-- An open set whose trace on the closed upper half-plane is `N ∪ b°`. -/
def sbO (θ φ ψ : ℝ) (f : ℝ → ℝ) : Set E2 :=
  insideOf (sigma θ φ ψ f ∪ base θ f) ∪ baseO θ f ∪ sbBox θ f

theorem insideOf_eq_inside (J : Set E2) : insideOf J = Jordan.inside J := rfl

theorem isCompact_sigma {θ φ ψ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    IsCompact (sigma θ φ ψ f) := by
  have c1 := continuous_ED1 (θ := θ) hf
  have c2 := continuous_ED2 (θ := θ) hf
  have c3 := continuous_Q1 (θ := θ) hf
  have c4 := continuous_Q2 (θ := θ) hf
  have c5 := continuous_EB1 (θ := θ) hf
  have c6 := continuous_EB2 (θ := θ) hf
  refine ((isCompact_Icc.image ?_).union (isCompact_Icc.image ?_)).union (isCompact_Icc.image ?_)
  · exact continuous_pt2.comp (c1.prodMk c2)
  · exact continuous_pt2.comp (c3.prodMk c4)
  · exact continuous_pt2.comp (c5.prodMk c6)

theorem isCompact_base (θ : ℝ) (f : ℝ → ℝ) : IsCompact (base θ f) := by
  rw [base_eq_image]
  exact isCompact_Icc.image (by fun_prop)

namespace HypP

variable {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ : ℝ} {Sb : Set ℝ} (H : HypP θ f f' φ ψ Sb)
include H

/-! ### Where `Σ ∪ b` lies -/

theorem sbP_mem : sbP θ f ∈ sigma θ φ ψ f := H.ED_mem ⟨le_rfl, H.hψ.le⟩
theorem sbQ_mem : sbQ θ f ∈ sigma θ φ ψ f := H.EB_mem ⟨by linarith [H.hψ], le_rfl⟩

/-- A point of `Σ` is an end of the base or lies in the open rectangle. -/
theorem sigma_cases {p : E2} (hp : p ∈ sigma θ φ ψ f) :
    p = sbP θ f ∨ p = sbQ θ f ∨
      (p 0 ∈ Ioo (Q1 θ f (θ / 2) - ell θ f f') (Q1 θ f (θ / 2) + ell θ f f') ∧ p 1 ∈ Ioo 0 1) := by
  by_cases h1 : p = sbP θ f
  · exact Or.inl h1
  by_cases h2 : p = sbQ θ f
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr (H.n1.2 p hp h1 h2))

/-- `Σ ∪ b` lies in the closed rectangle `[x₀ - ℓ, x₀ + ℓ] × [0, 1)`. -/
theorem J_rect {p : E2} (hp : p ∈ sigma θ φ ψ f ∪ base θ f) :
    p 0 ∈ Icc (Q1 θ f (θ / 2) - ell θ f f') (Q1 θ f (θ / 2) + ell θ f f') ∧ 0 ≤ p 1 ∧ p 1 < 1 := by
  have hl := H.hℓ
  rcases hp with hp | hp
  · rcases H.sigma_cases hp with rfl | rfl | ⟨h1, h2⟩
    · rw [H.sbP_eq]; simp only [pt_zero, pt_one]
      exact ⟨⟨le_rfl, by linarith⟩, le_rfl, one_pos⟩
    · rw [H.sbQ_eq]; simp only [pt_zero, pt_one]
      exact ⟨⟨by linarith, le_rfl⟩, le_rfl, one_pos⟩
    · exact ⟨Ioo_subset_Icc_self h1, h2.1.le, h2.2⟩
  · obtain ⟨h1, h2, h3⟩ := (H.mem_base_iff p).1 hp
    exact ⟨⟨h2, h3⟩, h1.ge, by rw [h1]; exact one_pos⟩

theorem J_subset_cap : sigma θ φ ψ f ∪ base θ f ⊆ cap θ f := fun p hp => by
  obtain ⟨h1, h2, h3⟩ := H.J_rect hp
  have := H.rect_mem h1 ⟨h2, h3.le⟩
  rwa [Obtuse.PatternI.pt_eta'] at this

/-- The open rectangle `(x₀ - ℓ, x₀ + ℓ) × (0, 1)` lies in `int K`. -/
theorem rectO_interior {p : E2}
    (h1 : p 0 ∈ Ioo (Q1 θ f (θ / 2) - ell θ f f') (Q1 θ f (θ / 2) + ell θ f f'))
    (h2 : p 1 ∈ Ioo (0 : ℝ) 1) : p ∈ interior (cap θ f) := by
  set R : Set E2 := {q | q 0 ∈ Ioo (Q1 θ f (θ / 2) - ell θ f f') (Q1 θ f (θ / 2) + ell θ f f') ∧
    q 1 ∈ Ioo (0 : ℝ) 1}
  have hR : IsOpen R := by
    have c0 : Continuous fun q : E2 => q 0 := by fun_prop
    have c1 : Continuous fun q : E2 => q 1 := by fun_prop
    exact (isOpen_Ioo.preimage c0).inter (isOpen_Ioo.preimage c1)
  have hRK : R ⊆ cap θ f := fun q hq => by
    have := H.rect_mem (Ioo_subset_Icc_self hq.1) (Ioo_subset_Icc_self hq.2)
    rwa [Obtuse.PatternI.pt_eta'] at this
  exact interior_mono hRK (hR.interior_eq.symm ▸ ⟨h1, h2⟩)

theorem cap_y {p : E2} (hp : p ∈ cap θ f) : 0 ≤ p 1 ∧ p 1 ≤ 1 := ⟨hp.1, hp.2.1⟩

theorem interior_cap_y' {p : E2} (hp : p ∈ interior (cap θ f)) : 0 < p 1 ∧ p 1 < 1 := by
  have hc : Continuous fun y : ℝ => pt (p 0) y := continuous_pt continuous_const continuous_id
  have ho : IsOpen ((fun y : ℝ => pt (p 0) y) ⁻¹' interior (cap θ f)) :=
    isOpen_interior.preimage hc
  have hm : p 1 ∈ (fun y : ℝ => pt (p 0) y) ⁻¹' interior (cap θ f) := by
    simp only [mem_preimage, Obtuse.PatternI.pt_eta']; exact hp
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho _ hm
  have h1 := interior_subset (hb (show p 1 - ε / 2 ∈ Metric.ball (p 1) ε by
    rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_neg (by linarith)]; linarith))
  have h2 := interior_subset (hb (show p 1 + ε / 2 ∈ Metric.ball (p 1) ε by
    rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith))
  have a1 := h1.1; have a2 := h2.2.1
  simp only [pt_one] at a1 a2
  constructor <;> linarith

/-! ### The Jordan split of `Σ ∪ b` -/

theorem jordan_J :
    Jordan.IsJordanSplit (sigma θ φ ψ f ∪ base θ f) ∧
      (∀ z ∈ Jordan.outside (sigma θ φ ψ f ∪ base θ f), wind (sbCyc θ φ ψ f) z = 0) ∧
      ((∀ z ∈ Jordan.inside (sigma θ φ ψ f ∪ base θ f), wind (sbCyc θ φ ψ f) z = 1) ∨
        (∀ z ∈ Jordan.inside (sigma θ φ ψ f ∪ base θ f), wind (sbCyc θ φ ψ f) z = -1)) ∧
      ∃ ε > 0, ∀ e, 0 < e → e < ε →
        Jordan.sidePt (sbP θ f) (sbQ θ f) e ∉ sigma θ φ ψ f ∪ base θ f ∧
        Jordan.sidePt (sbP θ f) (sbQ θ f) (-e) ∉ sigma θ φ ψ f ∪ base θ f ∧
        wind (sbCyc θ φ ψ f) (Jordan.sidePt (sbP θ f) (sbQ θ f) e) =
          wind (sbCyc θ φ ψ f) (Jordan.sidePt (sbP θ f) (sbQ θ f) (-e)) + 1 := by
  have h := H.segHyp.jordan
  rw [H.range_sbLoop] at h
  exact h

theorem split : Jordan.IsJordanSplit (sigma θ φ ψ f ∪ base θ f) := H.jordan_J.1

theorem isClosed_J : IsClosed (sigma θ φ ψ f ∪ base θ f) :=
  ((isCompact_sigma H.hf).union (isCompact_base θ f)).isClosed

theorem sidePt_eq (e : ℝ) :
    Jordan.sidePt (sbP θ f) (sbQ θ f) e = pt (Q1 θ f (θ / 2)) (e * (2 * ell θ f f')) := by
  have hd : sbQ θ f - sbP θ f = pt (2 * ell θ f f') 0 := by
    rw [H.sbP_eq, H.sbQ_eq]
    ext i; fin_cases i <;> simp [pt] <;> ring
  rw [Jordan.sidePt, H.sbMid_eq, hd]
  ext i; fin_cases i <;> simp [pt, Jordan.lnrm]

/-- The open lower half-plane lies in the unbounded component. -/
theorem lower_outside {p : E2} (hp : p 1 < 0) :
    p ∈ Jordan.outside (sigma θ φ ψ f ∪ base θ f) := by
  set L : Set E2 := {q | q 1 < 0}
  have hLJ : L ⊆ (sigma θ φ ψ f ∪ base θ f)ᶜ := fun q hq hqJ => by
    have := (H.J_rect hqJ).2.1
    exact absurd hq (not_lt.2 this)
  have hLc : IsPreconnected L := (convex_coord_lt 1 0).isPreconnected
  have hsub := hLc.subset_connectedComponentIn hp hLJ
  exact ⟨hLJ hp, fun hb => not_isBounded_lower 0 (hb.subset hsub)⟩

/-- The complement of the cap lies in the unbounded component. -/
theorem capc_outside {p : E2} (hp : p ∉ cap θ f) :
    p ∈ Jordan.outside (sigma θ φ ψ f ∪ base θ f) := by
  have hK := H.D.isCompact_cap
  have hconv := convex_cap θ f
  have hne : (cap θ f).Nonempty := ⟨_, H.J_subset_cap (Or.inl H.sbP_mem)⟩
  have hc := Jordan.isConnected_compl_convex hconv hK hne
  have hsubJ : (cap θ f)ᶜ ⊆ (sigma θ φ ψ f ∪ base θ f)ᶜ :=
    compl_subset_compl.2 H.J_subset_cap
  have hsub := hc.isPreconnected.subset_connectedComponentIn hp hsubJ
  exact ⟨hsubJ hp, fun hb => Jordan.not_isBounded_compl hK.isBounded (hb.subset hsub)⟩

/-- **`N` lies in the interior of the cap.** -/
theorem inside_subset_interior :
    insideOf (sigma θ φ ψ f ∪ base θ f) ⊆ interior (cap θ f) := by
  have hN : insideOf (sigma θ φ ψ f ∪ base θ f) ⊆ cap θ f := fun p hp => by
    by_contra hK
    exact Set.disjoint_left.1 (Jordan.disjoint_inside_outside _) hp (H.capc_outside hK)
  exact interior_maximal hN H.split.open_in

theorem inside_y {p : E2} (hp : p ∈ insideOf (sigma θ φ ψ f ∪ base θ f)) : 0 < p 1 ∧ p 1 < 1 :=
  H.interior_cap_y' (H.inside_subset_interior hp)

/-- **The winding number of `Σ ∪ b` is `1` on `N`**, and the points just above the middle of the
base are in `N`. -/
theorem wind_N :
    (∀ z ∈ insideOf (sigma θ φ ψ f ∪ base θ f), wind (sbCyc θ φ ψ f) z = 1) ∧
      ∃ ε > 0, ∀ e, 0 < e → e < ε →
        pt (Q1 θ f (θ / 2)) (e * (2 * ell θ f f')) ∈ insideOf (sigma θ φ ψ f ∪ base θ f) := by
  obtain ⟨hs, hout, hin, ε, hε, hjump⟩ := H.jordan_J
  have hl := H.hℓ
  have hup : ∀ e, 0 < e → e < ε →
      Jordan.sidePt (sbP θ f) (sbQ θ f) e ∈ insideOf (sigma θ φ ψ f ∪ base θ f) ∧
        wind (sbCyc θ φ ψ f) (Jordan.sidePt (sbP θ f) (sbQ θ f) e) = 1 := by
    intro e he heε
    obtain ⟨h1, h2, h3⟩ := hjump e he heε
    have hlow : Jordan.sidePt (sbP θ f) (sbQ θ f) (-e) ∈
        Jordan.outside (sigma θ φ ψ f ∪ base θ f) := by
      refine H.lower_outside ?_
      rw [H.sidePt_eq]; simp only [pt_one]; nlinarith
    rw [hout _ hlow, zero_add] at h3
    refine ⟨?_, h3⟩
    have hc := (Jordan.compl_eq_inside_union_outside (sigma θ φ ψ f ∪ base θ f)).subset h1
    rcases hc with hc | hc
    · exact hc
    · rw [hout _ hc] at h3; exact absurd h3 zero_ne_one
  refine ⟨?_, ε, hε, fun e he heε => by rw [← H.sidePt_eq]; exact (hup e he heε).1⟩
  rcases hin with hin | hin
  · exact hin
  · obtain ⟨h1, h2⟩ := hup (ε / 2) (by linarith) (by linarith)
    rw [hin _ h1] at h2; norm_num at h2

theorem inside_nonempty : (insideOf (sigma θ φ ψ f ∪ base θ f)).Nonempty := by
  obtain ⟨-, ε, hε, h⟩ := H.wind_N
  exact ⟨_, h (ε / 2) (by linarith) (by linarith)⟩

/-! ### `N` lies just above the open base -/

theorem pt_x0_baseO : pt (Q1 θ f (θ / 2)) 0 ∈ baseO θ f := by
  rw [H.mem_baseO_iff]; simp only [pt_zero, pt_one]
  exact ⟨trivial, by linarith [H.hℓ], by linarith [H.hℓ]⟩

theorem baseO_y {p : E2} (hp : p ∈ baseO θ f) : p 1 = 0 := ((H.mem_baseO_iff p).1 hp).1

theorem baseO_notMem_sigma {p : E2} (hp : p ∈ baseO θ f) : p ∉ sigma θ φ ψ f := by
  intro hs
  obtain ⟨h1, h2, h3⟩ := (H.mem_baseO_iff p).1 hp
  rcases H.sigma_cases hs with rfl | rfl | ⟨-, h⟩
  · rw [H.sbP_eq] at h2; simp at h2
  · rw [H.sbQ_eq] at h3; simp at h3
  · linarith [h.1]

/-- Near a point of `b°`, the points above the floor avoid `Σ ∪ b`. -/
theorem baseO_avoid {p : E2} (hp : p ∈ baseO θ f) :
    ∃ r > 0, ∀ q, dist q p < r → 0 < q 1 → q ∉ sigma θ φ ψ f ∪ base θ f := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isCompact_sigma (φ := φ) (ψ := ψ) H.hf).isClosed.isOpen_compl p
    (H.baseO_notMem_sigma hp)
  refine ⟨r, hr, fun q hq hq1 hJ => ?_⟩
  rcases hJ with hJ | hJ
  · exact hb (mem_ball.2 hq) hJ
  · have := ((H.mem_base_iff q).1 hJ).1; linarith

/-- **`N` lies just above every point of the open base.** -/
theorem halfDisc {p : E2} (hp : p ∈ baseO θ f) :
    ∃ r > 0, ∀ q, dist q p < r → 0 < q 1 → q ∈ insideOf (sigma θ φ ψ f ∪ base θ f) := by
  set J := sigma θ φ ψ f ∪ base θ f
  have hs := H.split
  set u : Set E2 := {p | ∃ r > 0, ∀ q, dist q p < r → 0 < q 1 → q ∈ Jordan.inside J}
  set v : Set E2 := {p | ∃ r > 0, ∀ q, dist q p < r → 0 < q 1 → q ∈ Jordan.outside J}
  have hopen : ∀ (A : Set E2), IsOpen {p : E2 | ∃ r > 0, ∀ q, dist q p < r → 0 < q 1 → q ∈ A} := by
    intro A
    refine Metric.isOpen_iff.2 fun p ⟨r, hr, h⟩ => ⟨r / 2, by linarith, fun p' hp' => ?_⟩
    refine ⟨r / 2, by linarith, fun q hq hq1 => h q ?_ hq1⟩
    have := dist_triangle q p' p
    rw [mem_ball] at hp'
    linarith
  -- the point at height `s` above a point of the floor
  have hab : ∀ {p : E2}, p 1 = 0 → ∀ s, 0 < s → dist (pt (p 0) s) p = s ∧ 0 < (pt (p 0) s) 1 := by
    intro p hp1 s hs
    refine ⟨?_, by simpa using hs⟩
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [pt_zero, pt_one, hp1, sub_self, Real.dist_eq, abs_zero, sub_zero]
    rw [sq_abs, show (0 : ℝ) ^ 2 + s ^ 2 = s ^ 2 by ring, Real.sqrt_sq hs.le]
  have hcover : baseO θ f ⊆ u ∪ v := by
    intro p hp
    obtain ⟨r, hr, havoid⟩ := H.baseO_avoid hp
    set D : Set E2 := ball p r ∩ {q | 0 < q 1}
    have hD : IsPreconnected D := ((convex_ball p r).inter (convex_coord_gt 1 0)).isPreconnected
    have hDJ : D ⊆ Jᶜ := fun q hq => havoid q hq.1 hq.2
    obtain ⟨d1, d2⟩ := hab (H.baseO_y hp) (r / 2) (by linarith)
    have hq0 : pt (p 0) (r / 2) ∈ D := ⟨by rw [mem_ball, d1]; linarith, d2⟩
    have hsub := hD.subset_connectedComponentIn hq0 hDJ
    rcases (Jordan.compl_eq_inside_union_outside J).subset (hDJ hq0) with h | h
    · refine Or.inl ⟨r, hr, fun q hq hq1 => ?_⟩
      rw [← hs.comp_in _ h]; exact hsub ⟨mem_ball.2 hq, hq1⟩
    · refine Or.inr ⟨r, hr, fun q hq hq1 => ?_⟩
      rw [← hs.comp_out _ h]; exact hsub ⟨mem_ball.2 hq, hq1⟩
  have hdisj : baseO θ f ∩ (u ∩ v) = ∅ := by
    refine eq_empty_of_forall_notMem fun p ⟨hp, ⟨r1, hr1, h1⟩, ⟨r2, hr2, h2⟩⟩ => ?_
    obtain ⟨d1, d2⟩ := hab (H.baseO_y hp) (min r1 r2 / 2) (by positivity)
    have hm1 : min r1 r2 / 2 < r1 := by linarith [min_le_left r1 r2, lt_min hr1 hr2]
    have hm2 : min r1 r2 / 2 < r2 := by linarith [min_le_right r1 r2, lt_min hr1 hr2]
    exact Set.disjoint_left.1 (Jordan.disjoint_inside_outside J) (h1 _ (by rw [d1]; exact hm1) d2)
      (h2 _ (by rw [d1]; exact hm2) d2)
  have hpre : IsPreconnected (baseO θ f) := (convex_openSegment _ _).isPreconnected
  rcases isPreconnected_iff_subset_of_disjoint.1 hpre u v (hopen _) (hopen _) hcover hdisj
    with hu | hv
  · exact hu hp
  · exfalso
    have hm := H.pt_x0_baseO
    obtain ⟨r, hr, h⟩ := hv hm
    obtain ⟨-, ε, hε, hN⟩ := H.wind_N
    have hl := H.hℓ
    set e := min (ε / 2) (r / (4 * ell θ f f'))
    have he : 0 < e := lt_min (by linarith) (by positivity)
    have heε : e < ε := (min_le_left _ _).trans_lt (by linarith)
    have he2 : e * (2 * ell θ f f') < r := by
      have : e ≤ r / (4 * ell θ f f') := min_le_right _ _
      have h4 : r / (4 * ell θ f f') * (2 * ell θ f f') = r / 2 := by field_simp; ring
      nlinarith
    obtain ⟨d1, d2⟩ := hab (p := pt (Q1 θ f (θ / 2)) 0) (by simp) (e * (2 * ell θ f f'))
      (by positivity)
    simp only [pt_zero] at d1 d2
    exact Set.disjoint_left.1 (Jordan.disjoint_inside_outside J) (hN e he heε)
      (h _ (by rw [d1]; exact he2) d2)

/-! ### The open set `O` -/

theorem sbP_eq' : ED1 θ f 0 = Q1 θ f (θ / 2) - ell θ f f' := H.ED_zero.1
theorem sbQ_eq' : EB1 θ f θ = Q1 θ f (θ / 2) + ell θ f f' := H.EB_self.1

theorem isOpen_sbO : IsOpen (sbO θ φ ψ f) := by
  rw [Metric.isOpen_iff]
  rintro p ((hN | hb) | hbox)
  · obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 H.split.open_in p hN
    exact ⟨r, hr, fun q hq => Or.inl (Or.inl (h hq))⟩
  · obtain ⟨r, hr, h⟩ := H.halfDisc hb
    obtain ⟨hp1, hp2, hp3⟩ := (H.mem_baseO_iff p).1 hb
    set d := min r (min (p 0 - (Q1 θ f (θ / 2) - ell θ f f')) (Q1 θ f (θ / 2) + ell θ f f' - p 0))
    have hd : 0 < d := lt_min hr (lt_min (by linarith) (by linarith))
    refine ⟨d, hd, fun q hq => ?_⟩
    rw [mem_ball] at hq
    have hx : |q 0 - p 0| < d := by
      have := Jordan.abs_coord_le_norm (q - p) 0
      rw [← dist_eq_norm] at this; simp only [PiLp.sub_apply] at this; linarith
    have hy : |q 1 - p 1| < d := by
      have := Jordan.abs_coord_le_norm (q - p) 1
      rw [← dist_eq_norm] at this; simp only [PiLp.sub_apply] at this; linarith
    have d1 : d ≤ p 0 - (Q1 θ f (θ / 2) - ell θ f f') := (min_le_right _ _).trans (min_le_left _ _)
    have d2 : d ≤ Q1 θ f (θ / 2) + ell θ f f' - p 0 := (min_le_right _ _).trans (min_le_right _ _)
    have hx1 : Q1 θ f (θ / 2) - ell θ f f' < q 0 := by linarith [neg_abs_le (q 0 - p 0)]
    have hx2 : q 0 < Q1 θ f (θ / 2) + ell θ f f' := by linarith [le_abs_self (q 0 - p 0)]
    rcases lt_trichotomy (q 1) 0 with h1 | h1 | h1
    · refine Or.inr ⟨?_, ?_, h1⟩
      · rw [H.sbP_eq']; exact hx1
      · rw [H.sbQ_eq']; exact hx2
    · exact Or.inl (Or.inr ((H.mem_baseO_iff q).2 ⟨h1, hx1, hx2⟩))
    · exact Or.inl (Or.inl (h q (hq.trans_le (min_le_left _ _)) h1))
  · have hO : IsOpen (sbBox θ f) := by
      have c0 : Continuous fun q : E2 => q 0 := by fun_prop
      have c1 : Continuous fun q : E2 => q 1 := by fun_prop
      exact (isOpen_lt continuous_const c0).inter ((isOpen_lt c0 continuous_const).inter
        (isOpen_lt c1 continuous_const))
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hO p hbox
    exact ⟨r, hr, fun q hq => Or.inr (h hq)⟩

theorem base_cases {p : E2} (hp : p ∈ base θ f) : p ∈ baseO θ f ∨ p ∈ sigma θ φ ψ f := by
  obtain ⟨h1, h2, h3⟩ := (H.mem_base_iff p).1 hp
  rcases h2.lt_or_eq with h2 | h2
  · rcases h3.lt_or_eq with h3 | h3
    · exact Or.inl ((H.mem_baseO_iff p).2 ⟨h1, h2, h3⟩)
    · refine Or.inr ?_
      have : p = sbQ θ f := by
        rw [H.sbQ_eq, ← Obtuse.PatternI.pt_eta' p, h1, h3]
      exact this ▸ H.sbQ_mem
  · refine Or.inr ?_
    have : p = sbP θ f := by
      rw [H.sbP_eq, ← Obtuse.PatternI.pt_eta' p, h1, ← h2]
    exact this ▸ H.sbP_mem

/-- **The boundary of `O` in the closed upper half-plane lies in `Σ`.** -/
theorem closure_sbO {p : E2} (hp : p ∈ closure (sbO θ φ ψ f)) (hy : 0 ≤ p 1) :
    p ∈ sbO θ φ ψ f ∨ p ∈ sigma θ φ ψ f := by
  have hbase : p ∈ base θ f → p ∈ sbO θ φ ψ f ∨ p ∈ sigma θ φ ψ f := fun hb =>
    (H.base_cases hb).imp (fun h => Or.inl (Or.inr h)) id
  rw [sbO, closure_union, closure_union] at hp
  rcases hp with (hp | hp) | hp
  · change p ∈ closure (Jordan.inside _) at hp
    rw [← H.split.open_in.interior_eq, closure_eq_interior_union_frontier] at hp
    rcases hp with hp | hp
    · exact Or.inl (Or.inl (Or.inl (interior_subset (interior_subset hp))))
    · have hp' : p ∈ frontier (connectedComponentIn (sigma θ φ ψ f ∪ base θ f)ᶜ
          (Classical.choose H.inside_nonempty)) := by
        rw [H.split.comp_in _ (Classical.choose_spec H.inside_nonempty)]
        rw [H.split.open_in.interior_eq] at hp
        exact hp
      rcases Jordan.frontier_comp_subset H.isClosed_J _ hp' with h | h
      · exact Or.inr h
      · exact hbase h
  · exact hbase ((isCompact_base θ f).isClosed.closure_subset_iff.2 (openSegment_subset_segment ℝ _ _) hp)
  · have hc : closure (sbBox θ f) ⊆ {q : E2 | ED1 θ f 0 ≤ q 0 ∧ q 0 ≤ EB1 θ f θ ∧ q 1 ≤ 0} := by
      have c0 : Continuous fun q : E2 => q 0 := by fun_prop
      have c1 : Continuous fun q : E2 => q 1 := by fun_prop
      refine closure_minimal (fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩) ?_
      exact (isClosed_le continuous_const c0).inter ((isClosed_le c0 continuous_const).inter
        (isClosed_le c1 continuous_const))
    obtain ⟨h1, h2, h3⟩ := hc hp
    refine hbase ((H.mem_base_iff p).2 ⟨le_antisymm h3 hy, ?_, ?_⟩)
    · rw [← H.sbP_eq']; exact h1
    · rw [← H.sbQ_eq']; exact h2

theorem sbO_upper {p : E2} (hp : p ∈ sbO θ φ ψ f) (hy : 0 ≤ p 1) :
    p ∈ insideOf (sigma θ φ ψ f ∪ base θ f) ∪ baseO θ f := by
  rcases hp with (h | h) | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h.2.2 (not_lt.2 hy)

/-! ### The wedges (proof of Proposition 13.3.5, "Which side of the arc?") -/

theorem mem_sbO_of_closure {p : E2} (hp : p ∈ closure (sbO θ φ ψ f)) (hy : 0 ≤ p 1) {t : ℝ}
    (ht : t ∈ Ioo 0 θ) (hw : InWedge θ f t (p 0) (p 1)) : p ∈ sbO θ φ ψ f := by
  rcases H.closure_sbO hp hy with h | h
  · exact h
  · exact absurd hw (H.n2 t ht p h)

theorem subset_sbO {C : Set E2} (hC : IsPreconnected C)
    (hW : ∀ p ∈ C, 0 ≤ p 1 ∧ ∃ t ∈ Ioo 0 θ, InWedge θ f t (p 0) (p 1))
    (hne : (C ∩ sbO θ φ ψ f).Nonempty) : C ⊆ sbO θ φ ψ f :=
  hC.subset_of_closure_inter_subset H.isOpen_sbO hne fun p hp => by
    obtain ⟨h0, t, ht, hw⟩ := hW p hp.2
    exact H.mem_sbO_of_closure hp.1 h0 ht hw

theorem mem_sbO_of_link {t x y x' y' : ℝ} (ht : t ∈ Ioo 0 θ) (hy : 0 ≤ y) (hy' : 0 ≤ y')
    (hw : InWedge θ f t x y) (hw' : InWedge θ f t x' y') (hU : pt x y ∈ sbO θ φ ψ f) :
    pt x' y' ∈ sbO θ φ ψ f := by
  set g : ℝ → E2 := fun s => pt ((1 - s) * x + s * x') ((1 - s) * y + s * y') with hg
  have hgc : Continuous g := continuous_pt (by fun_prop) (by fun_prop)
  have hC : IsPreconnected (g '' Icc 0 1) := isPreconnected_Icc.image _ hgc.continuousOn
  have hsub := H.subset_sbO hC (fun p hp => by
    obtain ⟨s, hs, rfl⟩ := hp
    simp only [hg, pt_zero, pt_one]
    exact ⟨by nlinarith [hs.1, hs.2], t, ht, ThreeSofa.Valid3.inWedge_segment hs hw hw'⟩)
    ⟨pt x y, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hg]⟩, hU⟩
  have := hsub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  simpa [hg] using this

/-- **A wedge of phase I meets the floor inside `b°`** (proof of Proposition 13.3.5: the inner
`β`-line of `W(t)`, `0 < t ≤ φ`, is tangent to the circular arc
`E_D(t) = E_D(0) + (sin t, 1 - cos t)/2` and meets the floor at `E_D(0)₁ + tan(t/2)/2`; by (N2)
the wedge stops before `E_B(θ)`). -/
theorem base_I' {t : ℝ} (ht0 : 0 < t) (ht : t ≤ φ) (hq : 0 < Q2 θ f t) :
    ∃ x, InWedge θ f t x 0 ∧
      x ∈ Ioo (Q1 θ f (θ / 2) - ell θ f f') (Q1 θ f (θ / 2) + ell θ f f') := by
  have h0 := H.h0
  have hπ := H.hπ
  have htI : t ∈ Ioo 0 θ := ⟨ht0, by linarith [H.hφm]⟩
  have htπ : t < π / 2 := by linarith [H.hφm]
  set L := Lw θ f t 0
  set R := Rw θ f t 0
  have hLR : L < R := Lw_lt_Rw h0 hπ htI hq
  have hL : L = ED1 θ f t + (0 - ED2 θ f t) * cos t / sin t :=
    Lw_eq_of_bval h0 hπ htI (Hyp.bval_ED_self t) 0
  obtain ⟨e1, e2⟩ := H.ED_phaseI ⟨ht0.le, ht⟩
  rw [e2, e1] at hL
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], htπ⟩
  have hc1 : cos t < 1 := by
    have := sin_sq_add_cos_sq t
    nlinarith
  have hL0 : ED1 θ f 0 < L := by
    rw [hL]
    have e : sin t / 2 + (0 - (1 - cos t) / 2) * cos t / sin t = (1 - cos t) / (2 * sin t) := by
      field_simp
      linear_combination sin_sq_add_cos_sq t
    rw [add_assoc, e]
    have : 0 < (1 - cos t) / (2 * sin t) := div_pos (by linarith) (by linarith)
    linarith
  have hLe : L < ED1 θ f t := by
    rw [hL, e1]
    have : 0 < (1 - cos t) / 2 * cos t / sin t := div_pos (mul_pos (by linarith) hc) hs
    have e : (0 - (1 - cos t) / 2) * cos t / sin t = -((1 - cos t) / 2 * cos t / sin t) := by ring
    rw [e]
    linarith
  have hex := H.ED1_lt_x0 ⟨ht0.le, ht.trans H.hφψ.le⟩
  have hED0 := H.ED_zero.1
  have hℓ := H.hℓ
  have hn' := H.n2 t htI _ (H.EB_mem ⟨by linarith [H.hψ], le_rfl⟩)
  simp only [pt_zero, pt_one, H.EB_self.1, H.EB_self.2] at hn'
  set m := (L + R) / 2
  have hmw : InWedge θ f t m 0 :=
    (inWedge_iff_slice h0 hπ htI m 0).2 ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hmR : m < Q1 θ f (θ / 2) + ell θ f f' := by
    by_contra hle
    push Not at hle
    refine hn' ((inWedge_iff_slice h0 hπ htI _ 0).2 ⟨by linarith, ?_⟩)
    simp only [m] at hle; linarith
  exact ⟨m, hmw, by rw [← hED0]; simp only [m]; linarith, hmR⟩

theorem base_I_O {t : ℝ} (ht0 : 0 < t) (ht : t ≤ φ) (hq : 0 < Q2 θ f t) :
    ∃ x, InWedge θ f t x 0 ∧ pt x 0 ∈ sbO θ φ ψ f := by
  obtain ⟨x, hw, hx⟩ := H.base_I' ht0 ht hq
  exact ⟨x, hw, Or.inl (Or.inr ((H.mem_baseO_iff _).2 (by simpa using hx)))⟩

/-- **The core wedges all meet `O`**: the points `coreMid(κ)` of `W(κ)`, `κ ∈ [φ, θ - φ]`, form
a connected family of wedge points above the floor, and `W(φ)` reaches the floor inside `b°`. -/
theorem coreMid_sbO {κ : ℝ} (hκ : κ ∈ Icc φ (θ - φ)) :
    pt (coreMid θ f κ) (Q2 θ f κ / 2) ∈ sbO θ φ ψ f := by
  set g : ℝ → E2 := fun κ => pt (coreMid θ f κ) (Q2 θ f κ / 2) with hg
  have hgc : ContinuousOn g (Icc φ (θ - φ)) := by
    have h := H.continuousOn_coreMid
    have hq := continuous_Q2 (θ := θ) H.hf
    simp only [hg, pt]
    fun_prop
  have hC : IsPreconnected (g '' Icc φ (θ - φ)) := isPreconnected_Icc.image _ hgc
  have hφI : φ ∈ Icc φ (θ - φ) := ⟨le_rfl, by linarith [H.hφm, H.hφ]⟩
  have hφθ : φ ∈ Ioo 0 θ := ⟨H.hφ, by linarith [H.hφm, H.hφ]⟩
  have hqφ := H.Q2_core_pos hφI
  obtain ⟨x, hw, hx⟩ := H.base_I_O H.hφ le_rfl hqφ
  have hgφ : g φ ∈ sbO θ φ ψ f :=
    H.mem_sbO_of_link hφθ le_rfl (by linarith) hw (H.coreMid_mem hφI) hx
  have hsub := H.subset_sbO hC (fun p hp => by
    obtain ⟨κ', hκ', rfl⟩ := hp
    simp only [hg, pt_zero, pt_one]
    exact ⟨by linarith [H.Q2_core_pos hκ'], κ', ⟨by linarith [hκ'.1, H.hφ],
      by linarith [hκ'.2, H.hφ]⟩, H.coreMid_mem hκ'⟩) ⟨_, ⟨φ, hφI, rfl⟩, hgφ⟩
  exact hsub ⟨κ, hκ, rfl⟩

/-- **Every open wedge above the floor lies in `O`**, for every `t ∈ [0, θ]`. -/
theorem wedge_sbO {t x y : ℝ} (ht : t ∈ Icc 0 θ) (hy : 0 ≤ y) (hw : InWedge θ f t x y) :
    pt x y ∈ sbO θ φ ψ f := by
  have h0 := H.h0
  have hπ := H.hπ
  have hφm := H.hφm
  have hφ := H.hφ
  rcases ht.1.eq_or_lt with h | ht0
  · exact absurd hw (not_inWedge_ends h0 hπ H.hf (Or.inl h.symm) hy)
  rcases ht.2.eq_or_lt with h | htθ
  · exact absurd hw (not_inWedge_ends h0 hπ H.hf (Or.inr h) hy)
  have htI : t ∈ Ioo 0 θ := ⟨ht0, htθ⟩
  have hq : y < Q2 θ f t := lt_Q2_of_inWedge h0 hπ ht hw
  rcases le_or_gt t φ with h | h
  · obtain ⟨x', hw', hU⟩ := H.base_I_O ht0 h (by linarith)
    exact H.mem_sbO_of_link htI le_rfl hy hw' hw hU
  rcases le_or_gt t (θ - φ) with h' | h'
  · have hκ : t ∈ Icc φ (θ - φ) := ⟨h.le, h'⟩
    exact H.mem_sbO_of_link htI (by linarith [H.Q2_core_pos hκ]) hy (H.coreMid_mem hκ) hw
      (H.coreMid_sbO hκ)
  · -- the last phase: mirror image of the first
    have hq' : 0 < Q2 θ f (θ - t) := by rw [H.Q2_refl]; linarith
    obtain ⟨x', hw', hx'⟩ := H.base_I' (t := θ - t) (by linarith) (by linarith) hq'
    have hwm : InWedge θ f t (Mid θ f - x') 0 := by
      have := (inWedge_mirror H.hf (θ - t) x' 0).1 hw'
      rwa [sub_sub_cancel] at this
    have hU : pt (Mid θ f - x') 0 ∈ sbO θ φ ψ f := by
      refine Or.inl (Or.inr ((H.mem_baseO_iff _).2 ?_))
      simp only [pt_zero, pt_one, H.Mid_eq]
      exact ⟨trivial, by linarith [hx'.2], by linarith [hx'.1]⟩
    exact H.mem_sbO_of_link htI le_rfl hy hwm hw hU

/-- **Every open wedge above the floor lies in `N ∪ b°`** (proof of Proposition 13.3.5). -/
theorem wedge_N {t x y : ℝ} (ht : t ∈ Icc 0 θ) (hy : 0 ≤ y) (hw : InWedge θ f t x y) :
    pt x y ∈ insideOf (sigma θ φ ψ f ∪ base θ f) ∪ baseO θ f :=
  H.sbO_upper (H.wedge_sbO ht hy hw) (by simpa using hy)

/-- **`S` lies in every hallway**: `S = K \ (N ∪ b°) ⊆ G_θ = sofaOfArm θ f`. -/
theorem sofaJ_subset : sofaJ θ φ ψ f ⊆ sofaOfArm θ f := by
  intro p hp
  rw [mem_sofaOfArm_iff' H.h0 H.hs.ne' H.hf]
  refine ⟨hp.1, fun t ht hw => hp.2 ?_⟩
  have := H.wedge_N ht hp.1.1 hw
  rwa [Obtuse.PatternI.pt_eta'] at this

end HypP

end AngledSofa.Ch13.P1335
