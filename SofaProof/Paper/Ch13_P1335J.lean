import SofaProof.Paper.Ch13_P1335Main

/-!
# Proposition 13.3.5 (Assembly): `N` as the interior of a Jordan curve, and `S` as a closed
# Jordan domain

Definition 13.3.4 takes `N` to be the interior of the Jordan curve `Σ ∪ b`, and
Proposition 13.3.5 states that `S = K \ (N ∪ b°)` is the closed Jordan domain bounded by
`J_S = (∂K \ b°) ∪ Σ`.  Mathlib has no Jordan curve theorem, so we take

* `insideOf J`: the union of the bounded connected components of `ℝ² \ J` (for a Jordan curve
  `J` this is its interior);
* `base`, `baseO`: the segment `b = [E_D(0), E_B(θ)]` and its relative interior `b°`;
* `sofaJ`: `S = K \ (insideOf (Σ ∪ b) ∪ b°)`, Definition 13.3.4 as printed.

Under the hypotheses `P1335.Hyp` (a balanced datum with `ρ_β ≥ 0`, `ℓ > 0`, (N1), (N2), and the
extra hypothesis `HeightGraph`) we prove, with no Jordan curve theorem:

* `ℝ² \ (Σ ∪ b)` is the disjoint union of two open connected sets, the bounded open niche
  `nicheO` (height by height) and the unbounded complement of the closed niche `nicheC`; hence
  these are its two connected components and `insideOf (Σ ∪ b) = nicheO`
  (`Hyp.insideOf_sigma_base`, `Hyp.comp_sigma_base`), and `niche = N ∪ b°` (`Hyp.niche_eq`), so
  `sofaJ = sofa` (`Hyp.sofa_eq_jordan`);
* `frontier S = (∂K \ b°) ∪ Σ` (`Hyp.frontier_sofa`), `S = closure (int S)`
  (`Hyp.closure_interior_sofa`), `int S` is connected and bounded (`Hyp.isConnected_interior_sofa`),
  `ℝ² \ S` is connected and unbounded (`Hyp.isConnected_compl_sofa`); hence `int S` and
  `ℝ² \ S` are the two components of `ℝ² \ J_S`, and `insideOf J_S = int S`
  (`Hyp.insideOf_jordanS`, `Hyp.comp_jordanS`).

The assembled statement is `proposition_13_3_5_jordan`.  It still assumes `HeightGraph`: it is
not derived here from the printed hypotheses of Proposition 13.3.5.
-/

noncomputable section

namespace AngledSofa.Ch13.P1335

open Real Set Filter Topology MeasureTheory FiveSofa ObtuseMono Bornology

set_option linter.unusedSectionVars false

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Bounded components -/

/-- **The union of the bounded connected components of `ℝ² \ J`.**  For a Jordan curve `J` this
is its interior. -/
def insideOf (J : Set E2) : Set E2 :=
  {p | p ∉ J ∧ IsBounded (connectedComponentIn Jᶜ p)}

theorem subset_comp {F T : Set E2} {c z : E2} (hT : IsPreconnected T) (hTF : T ⊆ F)
    (hz : z ∈ T) (hzc : z ∈ connectedComponentIn F c) : T ⊆ connectedComponentIn F c := by
  rw [connectedComponentIn_eq hzc]; exact hT.subset_connectedComponentIn hz hTF

theorem comp_eq_of_split {F A B : Set E2} (hAB : F = A ∪ B) (hA : IsOpen A) (hB : IsOpen B)
    (hd : Disjoint A B) (hAc : IsPreconnected A) {p : E2} (hp : p ∈ A) :
    connectedComponentIn F p = A := by
  refine subset_antisymm ?_ (hAc.subset_connectedComponentIn hp (hAB ▸ subset_union_left))
  have h := (isPreconnected_connectedComponentIn (x := p) (F := F)).subset_or_subset hA hB hd
    (hAB ▸ connectedComponentIn_subset F p)
  rcases h with h | h
  · exact h
  · exact absurd (h (mem_connectedComponentIn (hAB ▸ Or.inl hp))) (Set.disjoint_left.1 hd hp)

/-- If `ℝ² \ J` splits into two disjoint open preconnected sets, a bounded one `A` and an
unbounded one `B`, then they are its connected components and `A` is the inside. -/
theorem insideOf_eq_of_split {J A B : Set E2} (hAB : Jᶜ = A ∪ B) (hA : IsOpen A) (hB : IsOpen B)
    (hd : Disjoint A B) (hAc : IsPreconnected A) (hBc : IsPreconnected B) (hAb : IsBounded A)
    (hBb : ¬ IsBounded B) : insideOf J = A := by
  ext p
  constructor
  · rintro ⟨hpJ, hb⟩
    have : p ∈ A ∪ B := hAB ▸ hpJ
    rcases this with h | h
    · exact h
    · rw [comp_eq_of_split (hAB.trans (union_comm _ _)) hB hA hd.symm hBc h] at hb
      exact absurd hb hBb
  · intro hp
    have hpJ : p ∈ Jᶜ := hAB ▸ Or.inl hp
    exact ⟨hpJ, by rw [comp_eq_of_split hAB hA hB hd hAc hp]; exact hAb⟩

/-! ### Coordinates -/

theorem convex_coord_lt (i : Fin 2) (c : ℝ) : Convex ℝ {p : E2 | p i < c} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp at hab; subst hab; simpa using hy
  · have e : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_lt_mul_of_pos_left hx h, mul_le_mul_of_nonneg_left hy.le hb]

theorem convex_coord_gt (i : Fin 2) (c : ℝ) : Convex ℝ {p : E2 | c < p i} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp at hab; subst hab; simpa using hy
  · have e : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_lt_mul_of_pos_left hx h, mul_le_mul_of_nonneg_left hy.le hb]

theorem isOpen_coord_lt (i : Fin 2) (c : ℝ) : IsOpen {p : E2 | p i < c} :=
  isOpen_lt (by fun_prop) continuous_const

theorem isOpen_coord_gt (i : Fin 2) (c : ℝ) : IsOpen {p : E2 | c < p i} :=
  isOpen_lt continuous_const (by fun_prop)

/-- Points of a horizontal segment. -/
theorem seg_h {a c y : ℝ} {z : E2} (hz : z ∈ segment ℝ (pt a y) (pt c y)) :
    z 1 = y ∧ min a c ≤ z 0 ∧ z 0 ≤ max a c := by
  obtain ⟨α, β, hα, hβ, hαβ, h0, h1⟩ := segment_coord' hz
  simp only [pt_zero, pt_one] at h0 h1
  refine ⟨by rw [h1]; linear_combination y * hαβ, ?_, ?_⟩
  · rw [h0]
    have e : min a c = α * min a c + β * min a c := by rw [← add_mul, hαβ, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left a c) hα,
      mul_le_mul_of_nonneg_left (min_le_right a c) hβ]
  · rw [h0]
    have e : max a c = α * max a c + β * max a c := by rw [← add_mul, hαβ, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left a c) hα,
      mul_le_mul_of_nonneg_left (le_max_right a c) hβ]

/-- Points of a vertical segment. -/
theorem seg_v {x a c : ℝ} {z : E2} (hz : z ∈ segment ℝ (pt x a) (pt x c)) :
    z 0 = x ∧ min a c ≤ z 1 ∧ z 1 ≤ max a c := by
  obtain ⟨α, β, hα, hβ, hαβ, h0, h1⟩ := segment_coord' hz
  simp only [pt_zero, pt_one] at h0 h1
  refine ⟨by rw [h0]; linear_combination x * hαβ, ?_, ?_⟩
  · rw [h1]
    have e : min a c = α * min a c + β * min a c := by rw [← add_mul, hαβ, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left a c) hα,
      mul_le_mul_of_nonneg_left (min_le_right a c) hβ]
  · rw [h1]
    have e : max a c = α * max a c + β * max a c := by rw [← add_mul, hαβ, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left a c) hα,
      mul_le_mul_of_nonneg_left (le_max_right a c) hβ]

theorem seg_pre (a b : E2) : IsPreconnected (segment ℝ a b) := (convex_segment a b).isPreconnected

theorem isPreconnected_of_subset_comp {F : Set E2} {c : E2} (h : F ⊆ connectedComponentIn F c) :
    IsPreconnected F := by
  have e : connectedComponentIn F c = F := subset_antisymm (connectedComponentIn_subset F c) h
  rw [← e]; exact isPreconnected_connectedComponentIn

/-- A set containing points arbitrarily far below the floor is unbounded. -/
theorem not_isBounded_of_low {s : Set E2} (h : ∀ n : ℕ, ∃ p ∈ s, p 1 ≤ -n) : ¬ IsBounded s := by
  intro hb
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hb
  obtain ⟨n, hn⟩ := exists_nat_gt R
  obtain ⟨p, hp, hp1⟩ := h n
  have h1 := PiLp.norm_apply_le p 1
  have h2 : ‖p‖ ≤ R := by simpa using hR hp
  have h3 : (n : ℝ) ≤ ‖p 1‖ := by
    rw [Real.norm_eq_abs]; exact le_trans (by linarith) (neg_le_abs (p 1))
  linarith

theorem not_isBounded_lower (c : ℝ) : ¬ IsBounded {p : E2 | p 1 < c} :=
  not_isBounded_of_low fun n => ⟨pt 0 (min (-n) (c - 1)), by
    simp only [mem_ofPred_eq, pt_one]; linarith [min_le_right (-(n : ℝ)) (c - 1)], by
    simp only [pt_one]; exact min_le_left _ _⟩

theorem continuous_pt2 : Continuous fun q : ℝ × ℝ => pt q.1 q.2 := by unfold pt; fun_prop

theorem continuousOn_pt {X Y : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hX : ContinuousOn X D)
    (hY : ContinuousOn Y D) : ContinuousOn (fun q => pt (X q) (Y q)) D :=
  continuous_pt2.comp_continuousOn (hX.prodMk hY)

/-- The mirror image in the axis `x = M / 2`. -/
def mirrorM (M : ℝ) (p : E2) : E2 := pt (M - p 0) (p 1)

theorem continuous_mirrorM (M : ℝ) : Continuous (mirrorM M) := by
  unfold mirrorM pt; fun_prop

theorem mirrorM_mirrorM (M : ℝ) (p : E2) : mirrorM M (mirrorM M p) = p := by
  rw [← Obtuse.PatternI.pt_eta' p]; simp [mirrorM]

/-- An involution that maps a set into itself maps its interior into itself. -/
theorem mirror_interior {M : ℝ} {K : Set E2} (hK : ∀ p ∈ K, mirrorM M p ∈ K) {p : E2}
    (hp : p ∈ interior K) : mirrorM M p ∈ interior K := by
  rw [mem_interior_iff_mem_nhds] at hp ⊢
  have h := (continuous_mirrorM M).continuousAt (x := mirrorM M p)
  rw [ContinuousAt, mirrorM_mirrorM] at h
  exact Filter.mem_of_superset (h hp) fun q hq => by
    have := hK _ hq; rwa [mirrorM_mirrorM] at this

/-! ### The base, the open niche and the closed niche -/

/-- The base `b = [E_D(0), E_B(θ)]`. -/
def base (θ : ℝ) (f : ℝ → ℝ) : Set E2 :=
  segment ℝ (pt (ED1 θ f 0) (ED2 θ f 0)) (pt (EB1 θ f θ) (EB2 θ f θ))

/-- The relative interior `b°` of the base. -/
def baseO (θ : ℝ) (f : ℝ → ℝ) : Set E2 :=
  openSegment ℝ (pt (ED1 θ f 0) (ED2 θ f 0)) (pt (EB1 θ f θ) (EB2 θ f θ))

/-- The open niche `N`, height by height (the set `niche` without the open base). -/
def nicheO (θ φ ψ : ℝ) (f : ℝ → ℝ) : Set E2 :=
  {p | 0 < p 1 ∧ p 1 < Q2 θ f (θ / 2) ∧ SigmaData.σL θ f φ ψ (p 1) < p 0 ∧
    p 0 < Mid θ f - SigmaData.σL θ f φ ψ (p 1)}

/-- The closed niche `N̄ = N ∪ Σ ∪ b`, height by height. -/
def nicheC (θ φ ψ : ℝ) (f : ℝ → ℝ) : Set E2 :=
  {p | 0 ≤ p 1 ∧ p 1 ≤ Q2 θ f (θ / 2) ∧ SigmaData.σL θ f φ ψ (p 1) ≤ p 0 ∧
    p 0 ≤ Mid θ f - SigmaData.σL θ f φ ψ (p 1)}

namespace Hyp

variable {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ : ℝ} {Sb : Set ℝ} (H : Hyp θ f f' φ ψ Sb)
include H

theorem mem_base_iff (p : E2) :
    p ∈ base θ f ↔ p 1 = 0 ∧ Q1 θ f (θ / 2) - ell θ f f' ≤ p 0 ∧
      p 0 ≤ Q1 θ f (θ / 2) + ell θ f f' := by
  have hl := H.hℓ
  rw [base, H.ED_zero.1, H.ED_zero.2, H.EB_self.1, H.EB_self.2]
  constructor
  · intro hz
    obtain ⟨h1, h2, h3⟩ := seg_h hz
    exact ⟨h1, by rwa [min_eq_left (by linarith)] at h2, by rwa [max_eq_right (by linarith)] at h3⟩
  · rintro ⟨h1, h2, h3⟩
    have e := mem_segment_capPt_iff (a := Q1 θ f (θ / 2) - ell θ f f')
      (b := Q1 θ f (θ / 2) + ell θ f f') (c := 0) (by linarith) p
    exact e.2 ⟨h1, h2, h3⟩

theorem mem_baseO_iff (p : E2) :
    p ∈ baseO θ f ↔ p 1 = 0 ∧ Q1 θ f (θ / 2) - ell θ f f' < p 0 ∧
      p 0 < Q1 θ f (θ / 2) + ell θ f f' := by
  have hlt : Q1 θ f (θ / 2) - ell θ f f' < Q1 θ f (θ / 2) + ell θ f f' := by linarith [H.hℓ]
  rw [baseO, H.ED_zero.1, H.ED_zero.2, H.EB_self.1, H.EB_self.2]
  generalize Q1 θ f (θ / 2) - ell θ f f' = a at hlt ⊢
  generalize Q1 θ f (θ / 2) + ell θ f f' = c at hlt ⊢
  constructor
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
    obtain rfl : u = 1 - v := by linarith
    refine ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    have hca : c - a ≠ 0 := by linarith
    refine ⟨(c - p 0) / (c - a), (p 0 - a) / (c - a), div_pos (by linarith) (by linarith),
      div_pos (by linarith) (by linarith), by field_simp; ring, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
      field_simp; ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one, h1]
      ring

theorem baseO_subset_base : baseO θ f ⊆ base θ f := openSegment_subset_segment ℝ _ _

/-! ### The left half of `Σ` is the graph of `σ_L` -/

theorem σL_H : SigmaData.σL θ f φ ψ (Q2 θ f (θ / 2)) = Q1 θ f (θ / 2) := by
  rcases H.σL_cases ⟨H.H_pos.le, le_rfl⟩ with ⟨x, hx, e1, e2⟩ | ⟨x, hx, e1, e2⟩
  · exfalso
    have hm : ED2 θ f x ∈ ED2 θ f '' Icc 0 ψ := ⟨x, hx, rfl⟩
    rw [H.image_ED2, e2] at hm
    linarith [H.E_lt_H, hm.2]
  · rw [e1, H.hg.2.injOn hx ⟨le_rfl, H.m_lt_χ.le⟩ e2]

theorem σL_gt {y : ℝ} (hy : y ∈ Ioc 0 (Q2 θ f (θ / 2))) :
    Q1 θ f (θ / 2) - ell θ f f' < SigmaData.σL θ f φ ψ y := by
  rcases H.σL_cases ⟨hy.1.le, hy.2⟩ with ⟨x, hx, e, e'⟩ | ⟨x, hx, e, -⟩
  · rw [e]
    refine (H.rectED ⟨lt_of_le_of_ne hx.1 fun h => ?_, hx.2⟩).1.1
    rw [← h, H.ED2_zero] at e'
    exact hy.1.ne e'
  · rw [e]; exact (H.rectQ ⟨by linarith [hx.1, H.hφm], hx.2⟩).1.1

theorem σL_ED {x : ℝ} (hx : x ∈ Icc 0 ψ) :
    SigmaData.σL θ f φ ψ (ED2 θ f x) = ED1 θ f x := by
  have hm : ED2 θ f x ∈ Icc 0 (ED2 θ f ψ) := by
    rw [← H.image_ED2]; exact ⟨x, hx, rfl⟩
  obtain ⟨h1, h2⟩ := H.xD_spec hm
  simp only [SigmaData.σL, if_pos hm.2]
  rw [H.hg.1.injOn h1 hx h2]

theorem σL_Q {x : ℝ} (hx : x ∈ Icc (θ / 2) (θ - φ)) :
    SigmaData.σL θ f φ ψ (Q2 θ f x) = Q1 θ f x := by
  have hm : Q2 θ f x ∈ Icc (ED2 θ f ψ) (Q2 θ f (θ / 2)) := by
    rw [← H.image_Q2]; exact ⟨x, hx, rfl⟩
  by_cases hE : Q2 θ f x ≤ ED2 θ f ψ
  · have e : Q2 θ f x = Q2 θ f (θ - φ) := by rw [← H.E_eq]; exact le_antisymm hE hm.1
    have hxχ : x = θ - φ := H.hg.2.injOn hx ⟨H.m_lt_χ.le, le_rfl⟩ e
    rw [e, ← H.E_eq, H.σL_ED ⟨H.hψ.le, le_rfl⟩, H.D.junction1, hxχ]
  · obtain ⟨h1, h2⟩ := H.xQ_spec hm
    simp only [SigmaData.σL, if_neg hE]
    rw [H.hg.2.injOn h1 hx h2]

theorem ED2_mem {x : ℝ} (hx : x ∈ Icc 0 ψ) : ED2 θ f x ∈ Icc 0 (Q2 θ f (θ / 2)) := by
  have hm : ED2 θ f x ∈ ED2 θ f '' Icc 0 ψ := ⟨x, hx, rfl⟩
  rw [H.image_ED2] at hm
  exact ⟨hm.1, hm.2.trans H.E_lt_H.le⟩

theorem Q2_mem {x : ℝ} (hx : x ∈ Icc (θ / 2) (θ - φ)) : Q2 θ f x ∈ Icc 0 (Q2 θ f (θ / 2)) := by
  have hm : Q2 θ f x ∈ Q2 θ f '' Icc (θ / 2) (θ - φ) := ⟨x, hx, rfl⟩
  rw [H.image_Q2] at hm
  exact ⟨H.E_pos.le.trans hm.1, hm.2⟩

/-- **`Σ` is the union of the graph of `σ_L` over `[0, H]` and its mirrorM image.** -/
theorem mem_sigma_iff (p : E2) :
    p ∈ sigma θ φ ψ f ↔ p 1 ∈ Icc 0 (Q2 θ f (θ / 2)) ∧
      (p 0 = SigmaData.σL θ f φ ψ (p 1) ∨ p 0 = Mid θ f - SigmaData.σL θ f φ ψ (p 1)) := by
  constructor
  · rintro ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) <;> simp only [pt_zero, pt_one]
    · exact ⟨H.ED2_mem hx, Or.inl (H.σL_ED hx).symm⟩
    · rcases le_total (θ / 2) x with h | h
      · exact ⟨H.Q2_mem ⟨h, hx.2⟩, Or.inl (H.σL_Q ⟨h, hx.2⟩).symm⟩
      · have hx' : θ - x ∈ Icc (θ / 2) (θ - φ) := ⟨by linarith, by linarith [hx.1]⟩
        have e1 := H.σL_Q hx'
        rw [H.Q1_refl, H.Q2_refl] at e1
        exact ⟨by have := H.Q2_mem hx'; rwa [H.Q2_refl] at this, Or.inr (by rw [e1]; ring)⟩
    · have hx' : θ - x ∈ Icc 0 ψ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [H.EB1_eq, H.EB2_eq]
      exact ⟨H.ED2_mem hx', Or.inr (by rw [H.σL_ED hx'])⟩
  · rintro ⟨hy, h | h⟩
    · rw [← Obtuse.PatternI.pt_eta' p, h]; exact H.σL_mem_sigma hy
    · rw [← Obtuse.PatternI.pt_eta' p, h]; exact H.σL_mirror_mem_sigma hy

/-! ### The closed niche -/

theorem nicheO_subset_nicheC : nicheO θ φ ψ f ⊆ nicheC θ φ ψ f :=
  fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩

theorem sigma_subset_nicheC : sigma θ φ ψ f ⊆ nicheC θ φ ψ f := by
  intro p hp
  obtain ⟨hy, h⟩ := (H.mem_sigma_iff p).1 hp
  have h1 := H.σL_le hy
  have hM := H.Mid_eq
  refine ⟨hy.1, hy.2, ?_, ?_⟩ <;> rcases h with h | h <;> rw [h] <;> linarith

theorem base_subset_nicheC : base θ f ⊆ nicheC θ φ ψ f := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := (H.mem_base_iff p).1 hp
  have hM := H.Mid_eq
  refine ⟨h1.ge, h1.le.trans H.H_pos.le, ?_, ?_⟩ <;> rw [h1, H.σL_zero] <;> linarith

/-- `N̄ = N ∪ Σ ∪ b`. -/
theorem nicheC_eq : nicheC θ φ ψ f = nicheO θ φ ψ f ∪ (sigma θ φ ψ f ∪ base θ f) := by
  refine subset_antisymm (fun p hp => ?_) (union_subset H.nicheO_subset_nicheC
    (union_subset H.sigma_subset_nicheC H.base_subset_nicheC))
  obtain ⟨h0, hH, hl, hr⟩ := hp
  have hM := H.Mid_eq
  rcases eq_or_lt_of_le h0 with e | h0'
  · right; right
    rw [← e, H.σL_zero] at hl hr
    exact (H.mem_base_iff p).2 ⟨e.symm, hl, by linarith⟩
  rcases eq_or_lt_of_le hH with e | hH'
  · right; left
    rw [e, H.σL_H] at hl hr
    refine (H.mem_sigma_iff p).2 ⟨⟨h0, hH⟩, Or.inl ?_⟩
    rw [e, H.σL_H]; linarith
  rcases eq_or_lt_of_le hl with e | hl'
  · right; left; exact (H.mem_sigma_iff p).2 ⟨⟨h0, hH⟩, Or.inl e.symm⟩
  rcases eq_or_lt_of_le hr with e | hr'
  · right; left; exact (H.mem_sigma_iff p).2 ⟨⟨h0, hH⟩, Or.inr e⟩
  left; exact ⟨h0', hH', hl', hr'⟩

theorem nicheO_disjoint : Disjoint (nicheO θ φ ψ f) (sigma θ φ ψ f ∪ base θ f) := by
  refine Set.disjoint_left.2 fun p hp hq => ?_
  rcases hq with hq | hq
  · obtain ⟨-, h⟩ := (H.mem_sigma_iff p).1 hq
    rcases h with h | h <;> linarith [hp.2.2.1, hp.2.2.2]
  · exact hp.1.ne' ((H.mem_base_iff p).1 hq).1

theorem nicheO_eq_Uo : nicheO θ φ ψ f = Uo θ φ ψ f ∩ {p | 0 < p 1} := by
  ext p
  constructor
  · rintro ⟨h0, hH, hl, hr⟩
    have hy : p 1 ∈ Icc 0 (Q2 θ f (θ / 2)) := ⟨h0.le, hH.le⟩
    exact ⟨⟨hH, by rw [Lne_eq hy]; exact hl, by rw [Lne_eq hy]; exact hr⟩, h0⟩
  · rintro ⟨⟨hH, hl, hr⟩, h0⟩
    have hy : p 1 ∈ Icc 0 (Q2 θ f (θ / 2)) := ⟨h0.le, hH.le⟩
    rw [Lne_eq hy] at hl hr
    exact ⟨h0, hH, hl, hr⟩

theorem isOpen_nicheO : IsOpen (nicheO θ φ ψ f) := by
  rw [H.nicheO_eq_Uo]; exact H.isOpen_Uo.inter (isOpen_coord_gt 1 0)

theorem nicheC_eq_Lne : nicheC θ φ ψ f =
    {p | 0 ≤ p 1 ∧ p 1 ≤ Q2 θ f (θ / 2) ∧ Lne θ φ ψ f (p 1) ≤ p 0 ∧
      p 0 ≤ Mid θ f - Lne θ φ ψ f (p 1)} := by
  ext p
  constructor
  · rintro ⟨h0, hH, hl, hr⟩
    rw [mem_ofPred_eq, Lne_eq ⟨h0, hH⟩]; exact ⟨h0, hH, hl, hr⟩
  · rintro ⟨h0, hH, hl, hr⟩
    rw [Lne_eq ⟨h0, hH⟩] at hl hr; exact ⟨h0, hH, hl, hr⟩

theorem isClosed_nicheC : IsClosed (nicheC θ φ ψ f) := by
  rw [H.nicheC_eq_Lne]
  have hL := H.continuous_Lne
  have c0 : Continuous fun p : E2 => p 0 := by fun_prop
  have c1 : Continuous fun p : E2 => p 1 := by fun_prop
  exact (isClosed_le continuous_const c1).inter ((isClosed_le c1 continuous_const).inter
    ((isClosed_le (hL.comp c1) c0).inter (isClosed_le c0 (continuous_const.sub (hL.comp c1)))))

theorem nicheC_subset_cap : nicheC θ φ ψ f ⊆ cap θ f := by
  intro p hp
  obtain ⟨h0, hH, hl, hr⟩ := hp
  have h1 := H.σL_ge ⟨h0, hH⟩
  have hM := H.Mid_eq
  rw [← Obtuse.PatternI.pt_eta' p]
  exact H.rect_mem ⟨by linarith, by linarith⟩ ⟨h0, hH.trans H.H_lt_one.le⟩

theorem isBounded_nicheC : IsBounded (nicheC θ φ ψ f) :=
  H.D.isCompact_cap.isBounded.subset H.nicheC_subset_cap

theorem isPreconnected_nicheO : IsPreconnected (nicheO θ φ ψ f) := by
  set x₀ := Q1 θ f (θ / 2)
  set Hh := Q2 θ f (θ / 2)
  have hM : Mid θ f = 2 * x₀ := H.Mid_eq
  have hH : 0 < Hh := H.H_pos
  have hmid : ∀ y, 0 < y → y < Hh → pt x₀ y ∈ nicheO θ φ ψ f := fun y h0 h1 => by
    have := H.σL_lt ⟨h0.le, h1⟩
    refine ⟨by simpa using h0, by simpa using h1, ?_, ?_⟩ <;> simp only [pt_zero, pt_one] <;>
      linarith
  refine isPreconnected_of_forall (pt x₀ (Hh / 2)) fun p hp => ?_
  rw [← Obtuse.PatternI.pt_eta' p] at hp ⊢
  obtain ⟨h0, h1, hl, hr⟩ := hp
  simp only [pt_zero, pt_one] at h0 h1 hl hr
  refine ⟨segment ℝ (pt x₀ (Hh / 2)) (pt x₀ (p 1)) ∪ segment ℝ (pt x₀ (p 1)) (pt (p 0) (p 1)),
    ?_, Or.inl (left_mem_segment _ _ _), Or.inr (right_mem_segment _ _ _),
    (seg_pre _ _).union _ (right_mem_segment _ _ _) (left_mem_segment _ _ _) (seg_pre _ _)⟩
  rintro z (hz | hz)
  · obtain ⟨e0, e1, e2⟩ := seg_v hz
    rw [← Obtuse.PatternI.pt_eta' z, e0]
    exact hmid _ (lt_of_lt_of_le (lt_min (half_pos hH) h0) e1)
      (lt_of_le_of_lt e2 (max_lt (by linarith) h1))
  · obtain ⟨e0, e1, e2⟩ := seg_h hz
    have := H.σL_lt ⟨h0.le, h1⟩
    rw [← Obtuse.PatternI.pt_eta' z, e0]
    refine ⟨by simpa using h0, by simpa using h1, ?_, ?_⟩ <;> simp only [pt_zero, pt_one]
    · exact lt_of_lt_of_le (lt_min (by linarith) hl) e1
    · exact lt_of_le_of_lt e2 (max_lt (by linarith) hr)

theorem isPreconnected_compl_nicheC : IsPreconnected (nicheC θ φ ψ f)ᶜ := by
  set x₀ := Q1 θ f (θ / 2)
  set ℓ := ell θ f f'
  set Hh := Q2 θ f (θ / 2)
  set F := (nicheC θ φ ψ f)ᶜ
  have hM : Mid θ f = 2 * x₀ := H.Mid_eq
  have hℓ := H.hℓ
  have hH := H.H_pos
  set c₀ : E2 := pt x₀ (-1)
  set C := connectedComponentIn F c₀
  have hPm : {p : E2 | p 1 < 0} ⊆ F := fun p hp hc => absurd hc.1 (not_le.2 hp)
  have hPp : {p : E2 | Hh < p 1} ⊆ F := fun p hp hc => absurd hc.2.1 (not_le.2 hp)
  have hPl : {p : E2 | p 0 < x₀ - ℓ} ⊆ F := fun p hp hc => by
    have := H.σL_ge ⟨hc.1, hc.2.1⟩; exact absurd hc.2.2.1 (by simp only [mem_ofPred_eq] at hp; linarith)
  have hPr : {p : E2 | x₀ + ℓ < p 0} ⊆ F := fun p hp hc => by
    have := H.σL_ge ⟨hc.1, hc.2.1⟩; exact absurd hc.2.2.2 (by simp only [mem_ofPred_eq] at hp; linarith)
  have hc₀ : c₀ ∈ F := hPm (by simp [c₀])
  have hm : {p : E2 | p 1 < 0} ⊆ C :=
    (convex_coord_lt 1 0).isPreconnected.subset_connectedComponentIn (by simp [c₀]) hPm
  have hl : {p : E2 | p 0 < x₀ - ℓ} ⊆ C :=
    subset_comp (convex_coord_lt 0 _).isPreconnected hPl (z := pt (x₀ - ℓ - 1) (-1))
      (by simp) (hm (by simp))
  have hr : {p : E2 | x₀ + ℓ < p 0} ⊆ C :=
    subset_comp (convex_coord_gt 0 _).isPreconnected hPr (z := pt (x₀ + ℓ + 1) (-1))
      (by simp only [mem_ofPred_eq, pt_zero]; linarith) (hm (by simp))
  have hp : {p : E2 | Hh < p 1} ⊆ C :=
    subset_comp (convex_coord_gt 1 _).isPreconnected hPp (z := pt (x₀ - ℓ - 1) (Hh + 1))
      (by simp) (hl (by simp))
  refine isPreconnected_of_subset_comp (c := c₀) fun p hpF => ?_
  rcases lt_or_ge (p 1) 0 with h0 | h0
  · exact hm h0
  rcases lt_or_ge Hh (p 1) with h1 | h1
  · exact hp h1
  have hy : p 1 ∈ Icc 0 Hh := ⟨h0, h1⟩
  have hσ := H.σL_ge hy
  have hn : p 0 < SigmaData.σL θ f φ ψ (p 1) ∨ Mid θ f - SigmaData.σL θ f φ ψ (p 1) < p 0 := by
    by_contra hc
    push Not at hc
    exact hpF ⟨h0, h1, hc.1, hc.2⟩
  rw [← Obtuse.PatternI.pt_eta' p] at hpF ⊢
  rcases hn with hn | hn
  · refine subset_comp (seg_pre (pt (p 0) (p 1)) (pt (x₀ - ℓ - 1) (p 1))) (fun z hz => ?_)
      (right_mem_segment _ _ _) (hl (by simp)) (left_mem_segment _ _ _)
    obtain ⟨e0, e1, e2⟩ := seg_h hz
    intro hz'
    have := hz'.2.2.1
    rw [e0] at this
    have : max (p 0) (x₀ - ℓ - 1) < SigmaData.σL θ f φ ψ (p 1) := max_lt hn (by linarith)
    linarith
  · refine subset_comp (seg_pre (pt (p 0) (p 1)) (pt (x₀ + ℓ + 1) (p 1))) (fun z hz => ?_)
      (right_mem_segment _ _ _) (hr (by simp only [mem_ofPred_eq, pt_zero]; linarith))
      (left_mem_segment _ _ _)
    obtain ⟨e0, e1, e2⟩ := seg_h hz
    intro hz'
    have := hz'.2.2.2
    rw [e0] at this
    have : Mid θ f - SigmaData.σL θ f φ ψ (p 1) < min (p 0) (x₀ + ℓ + 1) :=
      lt_min hn (by linarith)
    linarith

/-- **The open niche is the interior of the Jordan curve `Σ ∪ b`**: `ℝ² \ (Σ ∪ b)` has exactly
two connected components, the bounded one `N` and the unbounded one `ℝ² \ N̄`, so the union of
its bounded components is `N`. -/
theorem compl_sigma_base : (sigma θ φ ψ f ∪ base θ f)ᶜ = nicheO θ φ ψ f ∪ (nicheC θ φ ψ f)ᶜ := by
  ext p
  constructor
  · intro hp
    by_cases hc : p ∈ nicheC θ φ ψ f
    · rw [H.nicheC_eq] at hc
      rcases hc with hc | hc
      · exact Or.inl hc
      · exact absurd hc hp
    · exact Or.inr hc
  · rintro (hp | hp) hq
    · exact Set.disjoint_left.1 H.nicheO_disjoint hp hq
    · exact hp (H.nicheC_eq ▸ Or.inr hq)

theorem insideOf_sigma_base : insideOf (sigma θ φ ψ f ∪ base θ f) = nicheO θ φ ψ f :=
  insideOf_eq_of_split H.compl_sigma_base H.isOpen_nicheO H.isClosed_nicheC.isOpen_compl
    (Set.disjoint_left.2 fun _p hp hq => hq (H.nicheO_subset_nicheC hp))
    H.isPreconnected_nicheO H.isPreconnected_compl_nicheC
    (H.isBounded_nicheC.subset H.nicheO_subset_nicheC)
    (fun hb => not_isBounded_lower 0 (hb.subset fun _p hp hc => absurd hc.1 (not_le.2 hp)))

/-- `N ∪ b°` (the paper's `N` together with the open base) is the set `niche`. -/
theorem niche_eq : niche θ φ ψ f = insideOf (sigma θ φ ψ f ∪ base θ f) ∪ baseO θ f := by
  rw [H.insideOf_sigma_base]
  have hM := H.Mid_eq
  ext p
  simp only [niche, Obtuse.PatternI.nicheOf, mem_ofPred_eq, mem_union, H.mem_baseO_iff]
  constructor
  · rintro ⟨h0, hH, hl, hr⟩
    rcases eq_or_lt_of_le h0 with e | h0'
    · right
      rw [← e, H.σL_zero] at hl hr
      exact ⟨e.symm, hl, by linarith⟩
    · left; exact ⟨h0', hH, hl, hr⟩
  · rintro (⟨h0, hH, hl, hr⟩ | ⟨e, hl, hr⟩)
    · exact ⟨h0.le, hH, hl, hr⟩
    · rw [e, H.σL_zero]
      exact ⟨le_rfl, H.H_pos, hl, by linarith⟩

/-! ### The interior of the cap -/

theorem rectO_subset : {p : E2 | Q1 θ f (θ / 2) - ell θ f f' < p 0 ∧
    p 0 < Q1 θ f (θ / 2) + ell θ f f' ∧ 0 < p 1 ∧ p 1 < 1} ⊆ interior (cap θ f) := by
  refine interior_maximal (fun p hp => ?_) ?_
  · rw [← Obtuse.PatternI.pt_eta' p]
    exact H.rect_mem ⟨hp.1.le, hp.2.1.le⟩ ⟨hp.2.2.1.le, hp.2.2.2.le⟩
  · exact (isOpen_coord_gt 0 _).inter ((isOpen_coord_lt 0 _).inter
      ((isOpen_coord_gt 1 _).inter (isOpen_coord_lt 1 _)))

theorem interior_cap_y {p : E2} (hp : p ∈ interior (cap θ f)) : 0 < p 1 ∧ p 1 < 1 := by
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

theorem nicheO_subset_interior : nicheO θ φ ψ f ⊆ interior (cap θ f) := by
  intro p hp
  have h1 := H.σL_ge ⟨hp.1.le, hp.2.1.le⟩
  have hM := H.Mid_eq
  exact H.rectO_subset ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2], hp.1,
    hp.2.1.trans H.H_lt_one⟩

theorem mirror_cap {p : E2} (hp : p ∈ cap θ f) : mirrorM (Mid θ f) p ∈ cap θ f := by
  simp only [cap, mem_ofPred_eq, mirrorM, pt_zero, pt_one] at hp ⊢
  exact H.D.cap_reflect hp

theorem mirror_nicheC {p : E2} (hp : p ∈ nicheC θ φ ψ f) : mirrorM (Mid θ f) p ∈ nicheC θ φ ψ f := by
  obtain ⟨h0, h1, h2, h3⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [mirrorM, pt_zero, pt_one] <;> linarith

theorem mirror_nicheC' {p : E2} (hp : mirrorM (Mid θ f) p ∈ nicheC θ φ ψ f) :
    p ∈ nicheC θ φ ψ f := by
  have := H.mirror_nicheC hp; rwa [mirrorM_mirrorM] at this

/-- The closed niche is the closure of the open niche. -/
theorem nicheC_subset_closure : nicheC θ φ ψ f ⊆ closure (nicheO θ φ ψ f) := by
  set Hh := Q2 θ f (θ / 2)
  set σ := SigmaData.σL θ f φ ψ
  have hM := H.Mid_eq
  set g := fun q : ℝ × ℝ => pt (σ q.1 + q.2 * (Mid θ f - 2 * σ q.1)) q.1
  have hσ : ContinuousOn (fun q : ℝ × ℝ => σ q.1) (Icc 0 Hh ×ˢ Icc 0 1) :=
    H.continuousOn_σL.comp continuousOn_fst fun q hq => hq.1
  have hg : ContinuousOn g (closure (Ioo 0 Hh ×ˢ Ioo (0 : ℝ) 1)) := by
    rw [closure_prod_eq, closure_Ioo H.H_pos.ne, closure_Ioo zero_ne_one]
    exact continuousOn_pt (hσ.add (continuousOn_snd.mul (continuousOn_const.sub
      (continuousOn_const.mul hσ)))) continuousOn_fst
  have himg : g '' (Ioo 0 Hh ×ˢ Ioo (0 : ℝ) 1) ⊆ nicheO θ φ ψ f := by
    rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    have h1 := H.σL_lt ⟨hy.1.le, hy.2⟩
    have hp : 0 < Mid θ f - 2 * σ y := by linarith
    refine ⟨by simpa [g] using hy.1, by simpa [g] using hy.2, ?_, ?_⟩ <;>
      simp only [g, pt_zero, pt_one] <;> nlinarith [hs.1, hs.2]
  intro p hp
  obtain ⟨h0, h1, h2, h3⟩ := hp
  have key : p ∈ g '' closure (Ioo 0 Hh ×ˢ Ioo (0 : ℝ) 1) := by
    rw [closure_prod_eq, closure_Ioo H.H_pos.ne, closure_Ioo zero_ne_one]
    rcases eq_or_lt_of_le h1 with e | e
    · refine ⟨(p 1, 0), ⟨⟨h0, h1⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
      have hσ1 : σ (p 1) = Q1 θ f (θ / 2) := by rw [e]; exact H.σL_H
      rw [e, H.σL_H] at h2 h3
      show pt _ _ = p
      conv_rhs => rw [← Obtuse.PatternI.pt_eta' p]
      simp only [zero_mul, add_zero]
      congr 1; rw [hσ1]; linarith
    · have h4 := H.σL_lt ⟨h0, e⟩
      have hd : 0 < Mid θ f - 2 * σ (p 1) := by linarith
      refine ⟨(p 1, (p 0 - σ (p 1)) / (Mid θ f - 2 * σ (p 1))), ⟨⟨h0, h1⟩, ⟨div_nonneg (by linarith)
        hd.le, (div_le_one hd).2 (by linarith)⟩⟩, ?_⟩
      show pt _ _ = p
      conv_rhs => rw [← Obtuse.PatternI.pt_eta' p]
      congr 1; rw [div_mul_cancel₀ _ hd.ne']; ring
  exact closure_mono himg (hg.image_closure key)

theorem nicheO_subset_Uo : nicheO θ φ ψ f ⊆ Uo θ φ ψ f := fun p hp => by
  rw [H.nicheO_eq_Uo] at hp; exact hp.1

/-- The closure of `Uo` above the floor is the closed niche. -/
theorem mem_closure_Uo_iff {p : E2} (hp : 0 ≤ p 1) :
    p ∈ closure (Uo θ φ ψ f) ↔ p ∈ nicheC θ φ ψ f := by
  constructor
  · intro h
    obtain ⟨hH, hl, hr⟩ := H.closure_Uo_subset h
    rw [H.nicheC_eq_Lne]; exact ⟨hp, hH, hl, hr⟩
  · intro h; exact closure_mono H.nicheO_subset_Uo (H.nicheC_subset_closure h)

/-- **The interior of `S`** is `int K \ N̄`. -/
theorem interior_sofa : interior (sofa θ φ ψ f) = interior (cap θ f) \ nicheC θ φ ψ f := by
  rw [H.sofa_eq_diff_Uo, Set.sdiff_eq, interior_inter, interior_compl]
  ext p
  simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h2 ((H.mem_closure_Uo_iff (H.interior_cap_y h1).1.le).2 h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h2 ((H.mem_closure_Uo_iff (H.interior_cap_y h1).1.le).1 h)⟩

theorem mirror_interior_sofa {p : E2} (hp : p ∈ interior (sofa θ φ ψ f)) :
    mirrorM (Mid θ f) p ∈ interior (sofa θ φ ψ f) := by
  rw [H.interior_sofa] at hp ⊢
  exact ⟨mirror_interior (fun q hq => H.mirror_cap hq) hp.1, fun h => hp.2 (H.mirror_nicheC' h)⟩

/-- Points just left of the left half of `Σ` are interior points of `S`; the graph of `σ_L` is
in the closure of the interior. -/
theorem graph_subset_closure {y : ℝ} (hy : y ∈ Icc 0 (Q2 θ f (θ / 2))) :
    pt (SigmaData.σL θ f φ ψ y) y ∈ closure (interior (sofa θ φ ψ f)) := by
  set Hh := Q2 θ f (θ / 2)
  set σ := SigmaData.σL θ f φ ψ
  set a := Q1 θ f (θ / 2) - ell θ f f'
  have hM := H.Mid_eq
  have hℓ := H.hℓ
  set g := fun q : ℝ × ℝ => pt (σ q.1 - q.2 * (σ q.1 - a)) q.1
  have hσ : ContinuousOn (fun q : ℝ × ℝ => σ q.1) (Icc 0 Hh ×ˢ Icc 0 1) :=
    H.continuousOn_σL.comp continuousOn_fst fun q hq => hq.1
  have hg : ContinuousOn g (closure (Ioc 0 Hh ×ˢ Ioo (0 : ℝ) 1)) := by
    rw [closure_prod_eq, closure_Ioc H.H_pos.ne, closure_Ioo zero_ne_one]
    exact continuousOn_pt (hσ.sub (continuousOn_snd.mul (hσ.sub continuousOn_const)))
      continuousOn_fst
  have himg : g '' (Ioc 0 Hh ×ˢ Ioo (0 : ℝ) 1) ⊆ interior (sofa θ φ ψ f) := by
    rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    have h1 := H.σL_gt hy
    have h2 := H.σL_le ⟨hy.1.le, hy.2⟩
    rw [H.interior_sofa]
    refine ⟨H.rectO_subset ⟨?_, ?_, ?_, ?_⟩, fun h => ?_⟩ <;> try simp only [g, pt_zero, pt_one]
    · nlinarith [hs.1, hs.2]
    · nlinarith [hs.1, hs.2]
    · exact hy.1
    · exact hy.2.trans_lt H.H_lt_one
    · have := h.2.2.1; simp only [g, pt_zero, pt_one] at this; nlinarith [hs.1, hs.2]
  have key : pt (σ y) y ∈ g '' closure (Ioc 0 Hh ×ˢ Ioo (0 : ℝ) 1) := by
    rw [closure_prod_eq, closure_Ioc H.H_pos.ne, closure_Ioo zero_ne_one]
    exact ⟨(y, 0), ⟨hy, ⟨le_rfl, zero_le_one⟩⟩, by simp [g]⟩
  exact closure_mono himg (hg.image_closure key)

theorem mem_niche_of_Uo {p : E2} (hp : p ∈ Uo θ φ ψ f) (hy : 0 ≤ p 1) : p ∈ niche θ φ ψ f := by
  obtain ⟨hH, hl, hr⟩ := hp
  have hy' : p 1 ∈ Icc 0 (Q2 θ f (θ / 2)) := ⟨hy, hH.le⟩
  rw [Lne_eq hy'] at hl hr
  exact ⟨hy, hH, hl, hr⟩

theorem niche_subset_Uo : niche θ φ ψ f ⊆ Uo θ φ ψ f := by
  rintro p ⟨hy, hH, hl, hr⟩
  have hy' : p 1 ∈ Icc 0 (Q2 θ f (θ / 2)) := ⟨hy, hH.le⟩
  exact ⟨hH, by rw [Lne_eq hy']; exact hl, by rw [Lne_eq hy']; exact hr⟩

/-! ### `S` is a closed Jordan domain -/

theorem Lne_lt {y : ℝ} (hy : y < Q2 θ f (θ / 2)) : Lne θ φ ψ f y < Q1 θ f (θ / 2) := by
  simp only [Lne]
  exact H.σL_lt ⟨le_max_left _ _, max_lt H.H_pos (min_lt_iff.2 (Or.inl hy))⟩

theorem isPreconnected_Uo : IsPreconnected (Uo θ φ ψ f) := by
  set x₀ := Q1 θ f (θ / 2)
  set Hh := Q2 θ f (θ / 2)
  have hM : Mid θ f = 2 * x₀ := H.Mid_eq
  have hH : 0 < Hh := H.H_pos
  have hmid : ∀ y, y < Hh → pt x₀ y ∈ Uo θ φ ψ f := fun y h1 => by
    have := H.Lne_lt h1
    refine ⟨by simpa using h1, ?_, ?_⟩ <;> simp only [pt_zero, pt_one] <;> linarith
  refine isPreconnected_of_forall (pt x₀ (-1)) fun p hp => ?_
  rw [← Obtuse.PatternI.pt_eta' p] at hp ⊢
  obtain ⟨h1, hl, hr⟩ := hp
  simp only [pt_zero, pt_one] at h1 hl hr
  refine ⟨segment ℝ (pt x₀ (-1)) (pt x₀ (p 1)) ∪ segment ℝ (pt x₀ (p 1)) (pt (p 0) (p 1)),
    ?_, Or.inl (left_mem_segment _ _ _), Or.inr (right_mem_segment _ _ _),
    (seg_pre _ _).union _ (right_mem_segment _ _ _) (left_mem_segment _ _ _) (seg_pre _ _)⟩
  rintro z (hz | hz)
  · obtain ⟨e0, e1, e2⟩ := seg_v hz
    rw [← Obtuse.PatternI.pt_eta' z, e0]
    exact hmid _ (lt_of_le_of_lt e2 (max_lt (by linarith) h1))
  · obtain ⟨e0, e1, e2⟩ := seg_h hz
    have := H.Lne_lt h1
    rw [← Obtuse.PatternI.pt_eta' z, e0]
    refine ⟨by simpa using h1, ?_, ?_⟩ <;> simp only [pt_zero, pt_one]
    · exact lt_of_lt_of_le (lt_min (by linarith) hl) e1
    · exact lt_of_le_of_lt e2 (max_lt (by linarith) hr)

/-- **The interior of `S` is connected.** -/
theorem isConnected_interior_sofa : IsConnected (interior (sofa θ φ ψ f)) := by
  set x₀ := Q1 θ f (θ / 2)
  set ℓ := ell θ f f'
  set a := x₀ - ℓ
  set Hh := Q2 θ f (θ / 2)
  set σ := SigmaData.σL θ f φ ψ
  set I := interior (sofa θ φ ψ f)
  have hM : Mid θ f = 2 * x₀ := H.Mid_eq
  have hℓ : 0 < ℓ := H.hℓ
  have hH : 0 < Hh := H.H_pos
  have hH1 : Hh < 1 := H.H_lt_one
  have hσH : σ Hh = x₀ := H.σL_H
  set ys := (1 + Hh) / 2
  set cs : E2 := pt x₀ ys
  have hIK : ∀ p ∈ I, p ∈ interior (cap θ f) ∧ p ∉ nicheC θ φ ψ f := fun p hp => by
    have h : p ∈ interior (sofa θ φ ψ f) := hp
    rw [H.interior_sofa] at h; exact h
  have hmkI : ∀ p, p ∈ interior (cap θ f) → p ∉ nicheC θ φ ψ f → p ∈ I := fun p h1 h2 => by
    show p ∈ interior (sofa θ φ ψ f)
    rw [H.interior_sofa]; exact ⟨h1, h2⟩
  have hcs : cs ∈ I := hmkI _ (H.rectO_subset ⟨by simp [cs]; linarith, by simp [cs]; linarith,
    by simp [cs, ys]; linarith, by simp [cs, ys]; linarith⟩) fun h => by
      have := h.2.1; simp only [cs, pt_one, ys] at this; linarith
  set C := connectedComponentIn I cs
  -- the part above the apex
  have hT : interior (cap θ f) ∩ {p | Hh < p 1} ⊆ C :=
    ((convex_cap θ f).interior.inter (convex_coord_gt 1 Hh)).isPreconnected.subset_connectedComponentIn
      ⟨(hIK cs hcs).1, by simp [cs, ys]; linarith⟩ fun p hp => hmkI p hp.1 fun h => by
        exact absurd h.2.1 (not_le.2 hp.2)
  -- a vertical segment from the apex height
  have hV : segment ℝ (pt (x₀ - ℓ / 2) Hh) (pt (x₀ - ℓ / 2) ys) ⊆ C := by
    refine subset_comp (seg_pre _ _) (fun z hz => ?_) (right_mem_segment _ _ _)
      (hT ⟨H.rectO_subset ⟨by simp; linarith, by simp; linarith, by simp [ys]; linarith,
        by simp [ys]; linarith⟩, by simp [ys]; linarith⟩)
    obtain ⟨e0, e1, e2⟩ := seg_v hz
    rw [min_eq_left (by simp only [ys]; linarith)] at e1
    rw [max_eq_right (by simp only [ys]; linarith)] at e2
    refine hmkI z (H.rectO_subset ⟨by linarith, by linarith, by linarith, by
      simp only [ys] at e2; linarith⟩) fun h => ?_
    have h1 : z 1 = Hh := le_antisymm h.2.1 e1
    have := h.2.2.1
    rw [h1, e0] at this
    change σ Hh ≤ x₀ - ℓ / 2 at this
    linarith
  -- the curve just left of the left half of `Σ`
  have hΓ : ∀ y₀, 0 < y₀ → y₀ ≤ Hh →
      (fun y => pt (σ y - (σ y - a) / 2) y) '' Icc y₀ Hh ⊆ C := by
    intro y₀ hy₀ hy₀H
    have hc : ContinuousOn (fun y => pt (σ y - (σ y - a) / 2) y) (Icc y₀ Hh) := by
      have hσc : ContinuousOn σ (Icc y₀ Hh) :=
        H.continuousOn_σL.mono (Icc_subset_Icc hy₀.le le_rfl)
      exact continuous_pt2.comp_continuousOn
        ((hσc.sub ((hσc.sub continuousOn_const).div_const 2)).prodMk continuousOn_id)
    have hz : pt (x₀ - ℓ / 2) Hh ∈ (fun y => pt (σ y - (σ y - a) / 2) y) '' Icc y₀ Hh :=
      ⟨Hh, ⟨hy₀H, le_rfl⟩, by
        show pt (σ Hh - (σ Hh - a) / 2) Hh = _
        rw [hσH]; congr 1; simp only [a]; ring⟩
    refine subset_comp (isPreconnected_Icc.image _ hc) ?_ hz (hV (left_mem_segment _ _ _))
    rintro _ ⟨y, hy, rfl⟩
    have h1 := H.σL_gt (y := y) ⟨hy₀.trans_le hy.1, hy.2⟩
    have h2 := H.σL_le (y := y) ⟨hy₀.le.trans hy.1, hy.2⟩
    refine hmkI _ (H.rectO_subset ⟨?_, ?_, ?_, ?_⟩) fun h => ?_ <;>
      try simp only [pt_zero, pt_one]
    · linarith
    · linarith
    · linarith [hy.1]
    · linarith [hy.2]
    · have := h.2.2.1; simp only [pt_zero, pt_one] at this; linarith
  -- points left of `Σ`
  have hleft : ∀ p ∈ I, p 1 ≤ Hh → p 0 < σ (p 1) → p ∈ C := by
    intro p hp hpH hpl
    obtain ⟨hpK, -⟩ := hIK p hp
    have hy := H.interior_cap_y hpK
    have h1 := H.σL_gt (y := p 1) ⟨hy.1, hpH⟩
    have h2 := H.σL_le (y := p 1) ⟨hy.1.le, hpH⟩
    set q := pt (σ (p 1) - (σ (p 1) - a) / 2) (p 1)
    have hqK : q ∈ interior (cap θ f) := H.rectO_subset ⟨by simp only [q, pt_zero]; linarith,
      by simp only [q, pt_zero]; linarith, by simp only [q, pt_one]; exact hy.1,
      by simp only [q, pt_one]; exact hy.2⟩
    have hqΓ : q ∈ C := hΓ (p 1) hy.1 hpH ⟨p 1, ⟨le_rfl, hpH⟩, rfl⟩
    rw [← Obtuse.PatternI.pt_eta' p] at hpK ⊢
    refine subset_comp (seg_pre (pt (p 0) (p 1)) q) (fun z hz => ?_) (right_mem_segment _ _ _)
      hqΓ (left_mem_segment _ _ _)
    have hzK := (convex_cap θ f).interior.segment_subset hpK hqK hz
    obtain ⟨e0, e1, e2⟩ := seg_h hz
    refine hmkI z hzK fun h => ?_
    have := h.2.2.1
    rw [e0] at this
    have : max (p 0) (σ (p 1) - (σ (p 1) - a) / 2) < σ (p 1) := max_lt hpl (by linarith)
    linarith
  -- the mirrorM image of `C` is in `C`
  have hmir : mirrorM (Mid θ f) '' C ⊆ C := by
    have hcs' : mirrorM (Mid θ f) cs = cs := by
      simp only [mirrorM, cs, pt_zero, pt_one]; congr 1; linarith
    refine (isPreconnected_connectedComponentIn.image _
      (continuous_mirrorM _).continuousOn).subset_connectedComponentIn
      ⟨cs, mem_connectedComponentIn hcs, hcs'⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    exact H.mirror_interior_sofa (connectedComponentIn_subset _ _ hq)
  refine ⟨⟨cs, hcs⟩, isPreconnected_of_subset_comp (c := cs) fun p hp => ?_⟩
  obtain ⟨hpK, hpN⟩ := hIK p hp
  have hy := H.interior_cap_y hpK
  rcases lt_or_ge Hh (p 1) with h1 | h1
  · exact hT ⟨hpK, h1⟩
  rcases lt_or_ge (p 0) (σ (p 1)) with h2 | h2
  · exact hleft p hp h1 h2
  have h3 : Mid θ f - σ (p 1) < p 0 := by
    by_contra hc
    exact hpN ⟨hy.1.le, h1, h2, not_lt.1 hc⟩
  have hm := hleft _ (H.mirror_interior_sofa hp) (by simpa [mirrorM] using h1)
    (by simp only [mirrorM, pt_zero, pt_one]; linarith)
  have := hmir ⟨_, hm, rfl⟩
  rwa [mirrorM_mirrorM] at this

/-- **The complement of `S` is connected.** -/
theorem isConnected_compl_sofa : IsConnected (sofa θ φ ψ f)ᶜ := by
  set x₀ := Q1 θ f (θ / 2)
  set F := (sofa θ φ ψ f)ᶜ
  have hK := H.D.isCompact_cap
  obtain ⟨a₁, ha₁⟩ := hK.bddBelow_image (f := fun p : E2 => p 0) (by fun_prop)
  obtain ⟨c₁, hc₁⟩ := hK.bddAbove_image (f := fun p : E2 => p 0) (by fun_prop)
  have hlo : ∀ p ∈ cap θ f, a₁ ≤ p 0 := fun p hp => ha₁ ⟨p, hp, rfl⟩
  have hhi : ∀ p ∈ cap θ f, p 0 ≤ c₁ := fun p hp => hc₁ ⟨p, hp, rfl⟩
  have hSK : ∀ p, p ∉ cap θ f → p ∈ F := fun p hp hS => hp hS.1
  have hPm : {p : E2 | p 1 < 0} ⊆ F := fun p hp => hSK p fun hc => absurd hc.1 (not_le.2 hp)
  have hPp : {p : E2 | 1 < p 1} ⊆ F := fun p hp => hSK p fun hc => absurd hc.2.1 (not_le.2 hp)
  have hPl : {p : E2 | p 0 < a₁} ⊆ F := fun p hp => hSK p fun hc =>
    absurd (hlo p hc) (not_le.2 hp)
  have hPr : {p : E2 | c₁ < p 0} ⊆ F := fun p hp => hSK p fun hc =>
    absurd (hhi p hc) (not_le.2 hp)
  set c₀ : E2 := pt x₀ (-1)
  set C := connectedComponentIn F c₀
  have hm : {p : E2 | p 1 < 0} ⊆ C :=
    (convex_coord_lt 1 0).isPreconnected.subset_connectedComponentIn (by simp [c₀]) hPm
  have hl : {p : E2 | p 0 < a₁} ⊆ C :=
    subset_comp (convex_coord_lt 0 _).isPreconnected hPl (z := pt (a₁ - 1) (-1))
      (by simp) (hm (by simp))
  have hr : {p : E2 | c₁ < p 0} ⊆ C :=
    subset_comp (convex_coord_gt 0 _).isPreconnected hPr (z := pt (c₁ + 1) (-1))
      (by simp) (hm (by simp))
  have hu : {p : E2 | 1 < p 1} ⊆ C :=
    subset_comp (convex_coord_gt 1 _).isPreconnected hPp (z := pt (a₁ - 1) 2)
      (by simp only [mem_ofPred_eq, pt_one]; norm_num) (hl (by simp))
  have hc₀U : c₀ ∈ Uo θ φ ψ f := by
    have := H.Lne_lt (y := -1) (by linarith [H.H_pos])
    have hM := H.Mid_eq
    refine ⟨by simp only [c₀, pt_one]; linarith [H.H_pos], ?_, ?_⟩ <;>
      simp only [c₀, pt_zero, pt_one] <;> linarith
  have hU : Uo θ φ ψ f ⊆ C :=
    subset_comp H.isPreconnected_Uo (fun p hp hS => hS.2 (H.mem_niche_of_Uo hp hS.1.1)) hc₀U
      (mem_connectedComponentIn (hPm (by simp [c₀])))
  -- a ray leaving the cap
  have hray : ∀ p w : E2, w 0 ^ 2 + w 1 ^ 2 = 1 → (∀ r : ℝ, 0 ≤ r → p + r • w ∈ F) → p ∈ C := by
    intro p w hw hF
    set s := 2 * (|p 0| + |p 1| + |a₁| + |c₁| + 2)
    have hs : 0 ≤ s := by positivity
    have hq : p + s • w ∈ C := by
      have e0 : (p + s • w) 0 = p 0 + s * w 0 := by simp
      have e1 : (p + s • w) 1 = p 1 + s * w 1 := by simp
      have b0 := le_abs_self (p 0); have b0' := neg_abs_le (p 0)
      have b1 := le_abs_self (p 1); have b1' := neg_abs_le (p 1)
      have ba := le_abs_self a₁; have ba' := neg_abs_le a₁
      have bc := le_abs_self c₁; have bc' := neg_abs_le c₁
      have hp1 := abs_nonneg (p 1)
      have hp0 := abs_nonneg (p 0)
      have ha0 := abs_nonneg a₁
      have hc0 := abs_nonneg c₁
      by_cases hw0 : 1 / 2 ≤ |w 0|
      · rcases le_or_gt 0 (w 0) with h | h
        · rw [abs_of_nonneg h] at hw0
          refine hr ?_; simp only [mem_ofPred_eq, e0]; nlinarith
        · rw [abs_of_neg h] at hw0
          refine hl ?_; simp only [mem_ofPred_eq, e0]; nlinarith
      · push Not at hw0
        have hw1 : 1 / 2 ≤ |w 1| := by
          by_contra hc; push Not at hc
          have := abs_lt.1 hw0; have := abs_lt.1 hc; nlinarith
        rcases le_or_gt 0 (w 1) with h | h
        · rw [abs_of_nonneg h] at hw1
          refine hu ?_; simp only [mem_ofPred_eq, e1]; nlinarith
        · rw [abs_of_neg h] at hw1
          refine hm ?_; simp only [mem_ofPred_eq, e1]; nlinarith
    have hc : ContinuousOn (fun r : ℝ => p + r • w) (Icc 0 s) := by fun_prop
    refine subset_comp (isPreconnected_Icc.image _ hc) ?_ ⟨s, ⟨hs, le_rfl⟩, rfl⟩ hq
      ⟨0, ⟨le_rfl, hs⟩, by simp⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hF r hr.1
  refine ⟨⟨c₀, hPm (by simp [c₀])⟩, isPreconnected_of_subset_comp (c := c₀) fun p hpF => ?_⟩
  by_cases hpU : p ∈ Uo θ φ ψ f
  · exact hU hpU
  have hpK : p ∉ cap θ f := fun hc => hpF ⟨hc, fun hn => hpU (H.niche_subset_Uo hn)⟩
  simp only [cap, mem_ofPred_eq, InCap, not_and, not_forall] at hpK
  rcases lt_or_ge (p 1) 0 with h0 | h0
  · exact hm h0
  rcases lt_or_ge 1 (p 1) with h1 | h1
  · exact hu h1
  obtain ⟨t, ht, hn⟩ := hpK h0 h1
  by_cases ha' : aval θ f t (p 0) (p 1) ≤ 0
  · have hb := hn ha'
    push Not at hb
    refine hray p (pt (-sin t) (cos t)) (by simp [sin_sq_add_cos_sq]) fun r hr => ?_
    refine hSK _ fun hc => ?_
    have := (hc.2.2 t ht).2
    have e : bval θ f t ((p + r • pt (-sin t) (cos t)) 0)
        ((p + r • pt (-sin t) (cos t)) 1) = bval θ f t (p 0) (p 1) + r := by
      simp only [bval, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
      linear_combination r * sin_sq_add_cos_sq t
    linarith
  · have ha := not_le.1 ha'
    refine hray p (pt (sin (θ - t)) (cos (θ - t))) (by simp [sin_sq_add_cos_sq]) fun r hr => ?_
    refine hSK _ fun hc => ?_
    have := (hc.2.2 t ht).1
    have e : aval θ f t ((p + r • pt (sin (θ - t)) (cos (θ - t))) 0)
        ((p + r • pt (sin (θ - t)) (cos (θ - t))) 1) = aval θ f t (p 0) (p 1) + r := by
      simp only [aval, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
      linear_combination r * sin_sq_add_cos_sq (θ - t)
    linarith

theorem not_isBounded_compl_sofa : ¬ IsBounded (sofa θ φ ψ f)ᶜ := fun hb =>
  not_isBounded_lower 0 (hb.subset fun _p hp hS => absurd hS.1.1 (not_le.2 hp))

theorem isBounded_interior_sofa : IsBounded (interior (sofa θ φ ψ f)) :=
  H.D.isCompact_cap.isBounded.subset (interior_subset.trans Set.sdiff_subset)

/-! ### The boundary of `S` -/

theorem cap_Uo {p : E2} (hK : p ∈ cap θ f) (hU : p ∈ Uo θ φ ψ f) :
    p ∈ nicheO θ φ ψ f ∨ p ∈ baseO θ f := by
  have hy : 0 ≤ p 1 := hK.1
  rcases eq_or_lt_of_le hy with e | h
  · right
    obtain ⟨-, hl, hr⟩ := hU
    have h0 : Lne θ φ ψ f (p 1) = Q1 θ f (θ / 2) - ell θ f f' := by
      rw [← e, Lne_eq ⟨le_rfl, H.H_pos.le⟩, H.σL_zero]
    rw [h0] at hl hr
    have hM := H.Mid_eq
    exact (H.mem_baseO_iff p).2 ⟨e.symm, hl, by linarith⟩
  · left; rw [H.nicheO_eq_Uo]; exact ⟨hU, h⟩

theorem baseO_subset_Uo : baseO θ f ⊆ Uo θ φ ψ f := by
  intro p hp
  obtain ⟨e, hl, hr⟩ := (H.mem_baseO_iff p).1 hp
  have h0 : Lne θ φ ψ f (p 1) = Q1 θ f (θ / 2) - ell θ f f' := by
    rw [e, Lne_eq ⟨le_rfl, H.H_pos.le⟩, H.σL_zero]
  have hM := H.Mid_eq
  refine ⟨by rw [e]; exact H.H_pos, by rw [h0]; exact hl, by rw [h0]; linarith⟩

theorem sigma_not_Uo {p : E2} (hp : p ∈ sigma θ φ ψ f) : p ∉ Uo θ φ ψ f := by
  rintro ⟨-, hl, hr⟩
  obtain ⟨hy, h⟩ := (H.mem_sigma_iff p).1 hp
  rw [Lne_eq hy] at hl hr
  rcases h with h | h <;> linarith

theorem base_sub {p : E2} (hb : p ∈ base θ f) (hb' : p ∉ baseO θ f) : p ∈ sigma θ φ ψ f := by
  obtain ⟨e, hl, hr⟩ := (H.mem_base_iff p).1 hb
  have hM := H.Mid_eq
  refine (H.mem_sigma_iff p).2 ⟨by rw [e]; exact ⟨le_rfl, H.H_pos.le⟩, ?_⟩
  rw [e, H.σL_zero]
  by_contra hc
  push Not at hc
  exact hb' ((H.mem_baseO_iff p).2 ⟨e, lt_of_le_of_ne hl (Ne.symm hc.1),
    lt_of_le_of_ne hr (by intro h; apply hc.2; linarith)⟩)

/-- A point of `S` in the closed niche is on `Σ`. -/
theorem sofa_nicheC {p : E2} (hp : p ∈ sofa θ φ ψ f) (hc : p ∈ nicheC θ φ ψ f) :
    p ∈ sigma θ φ ψ f := by
  rw [H.sofa_eq_diff_Uo] at hp
  rw [H.nicheC_eq] at hc
  rcases hc with hc | hc | hc
  · exact absurd (H.nicheO_subset_Uo hc) hp.2
  · exact hc
  · exact H.base_sub hc fun h => hp.2 (H.baseO_subset_Uo h)

/-- **The boundary of `S`** is `J_S = (∂K \ b°) ∪ Σ`. -/
theorem frontier_sofa :
    frontier (sofa θ φ ψ f) = (frontier (cap θ f) \ baseO θ f) ∪ sigma θ φ ψ f := by
  ext p
  rw [H.isClosed_sofa.frontier_eq, H.D.isCompact_cap.isClosed.frontier_eq, H.interior_sofa]
  constructor
  · rintro ⟨hS, hn⟩
    have hS' := hS
    rw [H.sofa_eq_diff_Uo] at hS'
    by_cases hc : p ∈ nicheC θ φ ψ f
    · exact Or.inr (H.sofa_nicheC hS hc)
    · exact Or.inl ⟨⟨hS'.1, fun hi => hn ⟨hi, hc⟩⟩, fun hb => hS'.2 (H.baseO_subset_Uo hb)⟩
  · rintro (⟨⟨hK, hi⟩, hb⟩ | hs)
    · refine ⟨?_, fun h => hi h.1⟩
      rw [H.sofa_eq_diff_Uo]
      exact ⟨hK, fun hU => (H.cap_Uo hK hU).elim (fun h => hi (H.nicheO_subset_interior h)) hb⟩
    · refine ⟨?_, fun h => h.2 (H.sigma_subset_nicheC hs)⟩
      rw [H.sofa_eq_diff_Uo]
      exact ⟨H.nicheC_subset_cap (H.sigma_subset_nicheC hs), H.sigma_not_Uo hs⟩

/-- **`S` is the closure of its interior.** -/
theorem closure_interior_sofa : closure (interior (sofa θ φ ψ f)) = sofa θ φ ψ f := by
  refine subset_antisymm (closure_minimal interior_subset H.isClosed_sofa) fun p hp => ?_
  by_cases hc : p ∈ nicheC θ φ ψ f
  · obtain ⟨hy, h⟩ := (H.mem_sigma_iff p).1 (H.sofa_nicheC hp hc)
    rcases h with h | h
    · rw [← Obtuse.PatternI.pt_eta' p, h]; exact H.graph_subset_closure hy
    · have hg := H.graph_subset_closure hy
      have hm : mirrorM (Mid θ f) '' closure (interior (sofa θ φ ψ f)) ⊆
          closure (interior (sofa θ φ ψ f)) :=
        ((continuous_mirrorM _).continuousOn.image_closure).trans (closure_mono (by
          rintro _ ⟨q, hq, rfl⟩; exact H.mirror_interior_sofa hq))
      have := hm ⟨_, hg, rfl⟩
      rwa [show mirrorM (Mid θ f) (pt (SigmaData.σL θ f φ ψ (p 1)) (p 1)) = p by
        rw [mirrorM]; simp only [pt_zero, pt_one]; rw [← h, Obtuse.PatternI.pt_eta']] at this
  · have hr : pt (Q1 θ f (θ / 2)) (1 / 2) ∈ interior (cap θ f) :=
      H.rectO_subset ⟨by simp only [pt_zero]; linarith [H.hℓ],
        by simp only [pt_zero]; linarith [H.hℓ], by simp, by simp only [pt_one]; norm_num⟩
    have hne : (interior (cap θ f)).Nonempty := ⟨_, hr⟩
    have hK : p ∈ closure (interior (cap θ f)) := by
      rw [(convex_cap θ f).closure_interior_eq_closure_of_nonempty_interior hne,
        H.D.isCompact_cap.isClosed.closure_eq]
      exact Set.sdiff_subset hp
    have := H.isClosed_nicheC.isOpen_compl.inter_closure ⟨hc, hK⟩
    rwa [Set.inter_comm, ← Set.sdiff_eq, ← H.interior_sofa] at this

theorem sofa_subset_cap : sofa θ φ ψ f ⊆ cap θ f := Set.sdiff_subset

/-- The Jordan curve `J_S = (∂K \ b°) ∪ Σ`. -/
def jordanS (θ φ ψ : ℝ) (f : ℝ → ℝ) : Set E2 := (frontier (cap θ f) \ baseO θ f) ∪ sigma θ φ ψ f

theorem compl_jordanS :
    (jordanS θ φ ψ f)ᶜ = interior (sofa θ φ ψ f) ∪ (sofa θ φ ψ f)ᶜ := by
  rw [jordanS, ← H.frontier_sofa, H.isClosed_sofa.frontier_eq]
  ext p
  simp only [mem_compl_iff, Set.mem_sdiff, not_and, not_not, mem_union]
  constructor
  · intro h; by_cases hp : p ∈ sofa θ φ ψ f
    · exact Or.inl (h hp)
    · exact Or.inr hp
  · rintro (h | h) hs
    · exact h
    · exact absurd hs h

theorem insideOf_jordanS : insideOf (jordanS θ φ ψ f) = interior (sofa θ φ ψ f) :=
  insideOf_eq_of_split H.compl_jordanS isOpen_interior H.isClosed_sofa.isOpen_compl
    (Set.disjoint_left.2 fun _p hp hq => hq (interior_subset hp))
    H.isConnected_interior_sofa.isPreconnected H.isConnected_compl_sofa.isPreconnected
    H.isBounded_interior_sofa H.not_isBounded_compl_sofa

theorem comp_jordanS {p : E2} (hp : p ∈ interior (sofa θ φ ψ f)) :
    connectedComponentIn (jordanS θ φ ψ f)ᶜ p = interior (sofa θ φ ψ f) :=
  comp_eq_of_split H.compl_jordanS isOpen_interior H.isClosed_sofa.isOpen_compl
    (Set.disjoint_left.2 fun _p hp hq => hq (interior_subset hp))
    H.isConnected_interior_sofa.isPreconnected hp

theorem comp_sigma_base {p : E2} (hp : p ∈ nicheO θ φ ψ f) :
    connectedComponentIn (sigma θ φ ψ f ∪ base θ f)ᶜ p = nicheO θ φ ψ f :=
  comp_eq_of_split H.compl_sigma_base H.isOpen_nicheO H.isClosed_nicheC.isOpen_compl
    (Set.disjoint_left.2 fun _p hp hq => hq (H.nicheO_subset_nicheC hp))
    H.isPreconnected_nicheO hp

theorem nicheO_nonempty : (nicheO θ φ ψ f).Nonempty := by
  have := H.σL_lt (y := Q2 θ f (θ / 2) / 2) ⟨by linarith [H.H_pos], by linarith [H.H_pos]⟩
  have hM := H.Mid_eq
  refine ⟨pt (Q1 θ f (θ / 2)) (Q2 θ f (θ / 2) / 2), ?_, ?_, ?_, ?_⟩ <;>
    simp only [pt_zero, pt_one] <;> linarith [H.H_pos]

/-- **`S = K \ (N ∪ b°)` with `N` the interior of the Jordan curve `Σ ∪ b`**, i.e. the union of
the bounded components of `ℝ² \ (Σ ∪ b)`. -/
theorem sofa_eq_jordan :
    sofa θ φ ψ f = cap θ f \ (insideOf (sigma θ φ ψ f ∪ base θ f) ∪ baseO θ f) := by
  rw [sofa, H.niche_eq]

end Hyp

end AngledSofa.Ch13.P1335

namespace AngledSofa.Ch13.P1335

open Real Set Filter Topology MeasureTheory FiveSofa ObtuseMono Bornology

/-- **The set `S` of Definition 13.3.4, as printed**: `S = K \ (N ∪ b°)`, where `N` is the interior
of the Jordan curve `Σ ∪ b` (the union of the bounded components of `ℝ² \ (Σ ∪ b)`, `insideOf`)
and `b°` the relative interior of the base `b = [E_D(0), E_B(θ)]`. -/
def sofaJ (θ φ ψ : ℝ) (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  cap θ f \ (insideOf (sigma θ φ ψ f ∪ base θ f) ∪ baseO θ f)

/-- **Proposition 13.3.5 (Assembly), with `N` as printed and the Jordan-domain clause.**
For a balanced datum with `ρ_β ≥ 0`, `ℓ > 0`, (N1), (N2) and `HeightGraph`:

* `N`, the union of the bounded components of `ℝ² \ (Σ ∪ b)`, is a connected component of
  `ℝ² \ (Σ ∪ b)` (the only bounded one), lies in `int K`, and is the height-by-height niche
  `nicheO`;
* `S = K \ (N ∪ b°)` is the closed Jordan domain bounded by `J_S = (∂K \ b°) ∪ Σ`: its boundary
  is `J_S`, it is the closure of its interior, its interior is connected and bounded and is a
  connected component of `ℝ² \ J_S` (the union of the bounded ones), and its complement is
  connected and unbounded;
* `S` is a pattern-I moving sofa of area `∫_0^θ ρ_β (1 + cos t) dt` (as in
  `proposition_13_3_5`). -/
theorem proposition_13_3_5_jordan {θ : ℝ} {f f' : ℝ → ℝ} {φ ψ : ℝ} {Sb : Set ℝ}
    (D : BalancedDatum θ f f' φ ψ Sb) (hρ : ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ φ ψ f t)
    (hℓ : 0 < ∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * cos t) (n1 : N1 θ φ ψ f f')
    (n2 : N2 θ φ ψ f) (hg : HeightGraph θ φ ψ f) :
    -- `N` is the interior of the Jordan curve `Σ ∪ b`
    insideOf (sigma θ φ ψ f ∪ base θ f) = nicheO θ φ ψ f ∧
      (insideOf (sigma θ φ ψ f ∪ base θ f)).Nonempty ∧
      (∀ p ∈ insideOf (sigma θ φ ψ f ∪ base θ f),
        connectedComponentIn (sigma θ φ ψ f ∪ base θ f)ᶜ p =
          insideOf (sigma θ φ ψ f ∪ base θ f)) ∧
      insideOf (sigma θ φ ψ f ∪ base θ f) ⊆ interior (cap θ f) ∧
      -- `S` is the closed Jordan domain bounded by `(∂K \ b°) ∪ Σ`
      sofaJ θ φ ψ f = sofa θ φ ψ f ∧
      frontier (sofaJ θ φ ψ f) = (frontier (cap θ f) \ baseO θ f) ∪ sigma θ φ ψ f ∧
      closure (interior (sofaJ θ φ ψ f)) = sofaJ θ φ ψ f ∧
      IsConnected (interior (sofaJ θ φ ψ f)) ∧ IsBounded (interior (sofaJ θ φ ψ f)) ∧
      (∀ p ∈ interior (sofaJ θ φ ψ f),
        connectedComponentIn ((frontier (cap θ f) \ baseO θ f) ∪ sigma θ φ ψ f)ᶜ p =
          interior (sofaJ θ φ ψ f)) ∧
      insideOf ((frontier (cap θ f) \ baseO θ f) ∪ sigma θ φ ψ f) = interior (sofaJ θ φ ψ f) ∧
      IsConnected (sofaJ θ φ ψ f)ᶜ ∧ ¬ IsBounded (sofaJ θ φ ψ f)ᶜ ∧
      -- `S` is a pattern-I moving sofa, with the area (13.4)
      (sofaJ θ φ ψ f).Nonempty ∧ IsCompact (sofaJ θ φ ψ f) ∧ IsConnected (sofaJ θ φ ψ f) ∧
      sofaJ θ φ ψ f ⊆ cap θ f ∧ sofaJ θ φ ψ f ⊆ Sofa.Hstrip ∧
      ContinuousOn (outerCorner θ f) (Icc 0 θ) ∧
      outerCorner θ f 0 1 = 1 ∧ outerCorner θ f θ 1 = 1 ∧
      (∀ t ∈ Icc 0 θ, sofaJ θ φ ψ f ⊆ Acute.hallAt θ t (outerCorner θ f t)) ∧
      IsMovingSofa θ (sofaJ θ φ ψ f) (fun t =>
        (rotateTranslate ↑((t : ℝ) * θ : ℝ) (pathOfArm θ f ((t : ℝ) * θ))).symm) ∧
      volume (sofaJ θ φ ψ f) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..θ, rhoBeta θ f f' t * (1 + cos t)) := by
  have H : Hyp θ f f' φ ψ Sb := ⟨D, hρ, hℓ, n1, n2, hg⟩
  have hS : sofaJ θ φ ψ f = sofa θ φ ψ f := H.sofa_eq_jordan.symm
  have hN := H.insideOf_sigma_base
  rw [hS, hN]
  exact ⟨rfl, H.nicheO_nonempty, fun p hp => H.comp_sigma_base hp, H.nicheO_subset_interior,
    rfl, H.frontier_sofa, H.closure_interior_sofa, H.isConnected_interior_sofa,
    H.isBounded_interior_sofa, fun p hp => H.comp_jordanS hp, H.insideOf_jordanS,
    H.isConnected_compl_sofa, H.not_isBounded_compl_sofa,
    proposition_13_3_5 D hρ hℓ n1 n2 hg⟩

end AngledSofa.Ch13.P1335
