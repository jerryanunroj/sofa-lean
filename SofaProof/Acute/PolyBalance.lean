import SofaProof.Acute.PolyGraph
import SofaProof.Acute.CapNiche
import Sofa.PolyBalance

/-!
# Balanced maximum polygon caps (Theorems 6.5.4 and 6.5.5)

The port of sofa-formal's `Sofa/PolyBalance.lean` (Baek's Theorems 3.4.9 and 3.4.10) to the
angled hallway, in the graph representation of `PolyGraph.lean`. It proves the basic properties of
`capHθ` (convex, compact, monotone, translation invariant), the criterion for `capHθ h` to be a
polygon cap, Lemma 6.5.2, Lemma 6.5.3, Theorem 6.5.4 in graph form (`IsMaxPolyCapθ.balanced`:
`σ = τ` for the graph lengths `sigmaHθ`, `tauHθ`) and Theorem 6.5.5 in graph form
(`polyNiche_subset_of_balancedθ`).

The corners `o_ω`, `A`, `C` of Baek's right-angled caps become `topC θ ω = (tan(ε/2), 1)` and the
corners `V_R = cornerR θ K`, `V_L = cornerL θ ω K` of Section 5.5.
-/

noncomputable section

open Real Set Filter Topology MeasureTheory Sofa
open scoped RealInnerProductSpace

namespace AngledSofa.Acute

variable {θ ω : ℝ} {Θ : Finset ℝ}

section CapH

variable (hP : PolySetupθ θ ω Θ)
include hP

lemma capH_eq_iInterθ (h : ℝ → ℝ) :
    capHθ θ ω Θ h = (⋂ s ∈ diamondθFin θ ω Θ, hpLe s (h s)) ∩ ⋂ s ∈ fanθFin θ ω, hpGe s (h s - 1) := by
  ext p
  rw [mem_capH_iffθ hP]
  simp only [mem_inter_iff, mem_iInter₂, hpLe, hpGe, mem_ofPred_eq]
  exact ⟨fun hp => ⟨hp.2, hp.1⟩, fun hp => ⟨hp.2, hp.1⟩⟩

lemma convex_capHθ (h : ℝ → ℝ) : Convex ℝ (capHθ θ ω Θ h) := by
  rw [capH_eq_iInterθ hP]
  exact (convex_iInter₂ fun s _ => convex_halfSpace_le (isLinearMap_inner_u s) _).inter
    (convex_iInter₂ fun s _ => convex_halfSpace_ge (isLinearMap_inner_u s) _)

lemma isClosed_capHθ (h : ℝ → ℝ) : IsClosed (capHθ θ ω Θ h) := by
  rw [capH_eq_iInterθ hP]
  exact (isClosed_biInter fun s _ => isClosed_hpLe s (h s)).inter
    (isClosed_biInter fun s _ => isClosed_hpGe s (h s - 1))

lemma isBounded_capHθ (h : ℝ → ℝ) : Bornology.IsBounded (capHθ θ ω Θ h) := by
  obtain ⟨t, ht⟩ := hP.nonempty
  have hsa := hP.sin_al_pos ht
  have hca := hP.cos_al_pos ht
  have hsb := hP.sin_be_pos ht
  have hcb := hP.cos_be_neg ht
  set b := |h (π / 2)| + 1 with hb
  have hb0 : 0 ≤ b := by positivity
  refine Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := (0 : ℝ²))
    (r := ((|h (al θ t)| + b) / cos (al θ t) + (|h (be t)| + b) / (-cos (be t))) + b)) ?_
  intro p hp
  rw [mem_closedBall_zero_iff]
  obtain ⟨hlow, hup⟩ := (mem_capH_iffθ hP).1 hp
  have h1 := hup _ (al_mem_diamondθFin ht)
  have h2 := hup _ (be_mem_diamondθFin ht)
  have h3 := hup _ (mem_diamondθFin_of_fan (pi_div_two_mem_fanθFin θ ω))
  have h4 := hlow _ (pi_div_two_mem_fanθFin θ ω)
  rw [inner_u_pi_div_two] at h3 h4
  rw [inner_u_decomp] at h1 h2
  have hy : |p 1| ≤ b := by
    rw [abs_le, hb]
    constructor
    · linarith [neg_abs_le (h (π / 2))]
    · linarith [le_abs_self (h (π / 2))]
  have hy' := abs_le.1 hy
  have hx : |p 0| ≤ (|h (al θ t)| + b) / cos (al θ t) + (|h (be t)| + b) / (-cos (be t)) := by
    have e1 : p 0 ≤ (|h (al θ t)| + b) / cos (al θ t) := by
      rw [le_div_iff₀ hca]
      have hA := mul_le_mul_of_nonneg_right (by linarith [hy'.1] : -p 1 ≤ b) hsa.le
      have hB := mul_le_mul_of_nonneg_left (sin_le_one (al θ t)) hb0
      have := le_abs_self (h (al θ t))
      nlinarith
    have e2 : -((|h (be t)| + b) / (-cos (be t))) ≤ p 0 := by
      rw [neg_le, le_div_iff₀ (neg_pos.2 hcb)]
      have hA := mul_le_mul_of_nonneg_right (by linarith [hy'.1] : -p 1 ≤ b) hsb.le
      have hB := mul_le_mul_of_nonneg_left (sin_le_one (be t)) hb0
      have := le_abs_self (h (be t))
      nlinarith
    have hA : 0 ≤ (|h (al θ t)| + b) / cos (al θ t) := by positivity
    have hB : 0 ≤ (|h (be t)| + b) / (-cos (be t)) := div_nonneg (by positivity) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  exact norm_le_add_of_abs_coord_le hx hy

lemma isCompact_capHθ (h : ℝ → ℝ) : IsCompact (capHθ θ ω Θ h) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_capHθ hP h) (isBounded_capHθ hP h)

lemma capH_monoθ {h h' : ℝ → ℝ} (hle : ∀ s ∈ diamondθFin θ ω Θ, h s ≤ h' s)
    (heq : ∀ s ∈ fanθFin θ ω, h' s = h s) : capHθ θ ω Θ h ⊆ capHθ θ ω Θ h' := by
  intro p hp
  obtain ⟨hlow, hup⟩ := (mem_capH_iffθ hP).1 hp
  refine (mem_capH_iffθ hP).2 ⟨fun s hs => ?_, fun s hs => (hup s hs).trans (hle s hs)⟩
  rw [heq s hs]
  exact hlow s hs

lemma nicheH_monoθ {h h' : ℝ → ℝ} (hle : ∀ s ∈ diamondθFin θ ω Θ, h s ≤ h' s)
    (heq : ∀ s ∈ fanθFin θ ω, h' s = h s) :
    nicheHθ θ ω Θ hP.nonempty h ⊆ nicheHθ θ ω Θ hP.nonempty h' := by
  intro p hp
  obtain ⟨hlow, t, ht, h1, h2⟩ := (mem_nicheH_iffθ hP).1 hp
  refine (mem_nicheH_iffθ hP).2 ⟨fun s hs => ?_, t, ht, ?_, ?_⟩
  · rw [heq s hs]; exact hlow s hs
  · exact h1.trans_le (by linarith [hle _ (al_mem_diamondθFin ht)])
  · exact h2.trans_le (by linarith [hle _ (be_mem_diamondθFin ht)])

lemma supportFn_capH_leθ (h : ℝ → ℝ) {s : ℝ} (hs : s ∈ diamondθFin θ ω Θ)
    (hne : (capHθ θ ω Θ h).Nonempty) : supportFn (capHθ θ ω Θ h) s ≤ h s := by
  rw [supportFn_le_iff (isCompact_capHθ hP h) hne]
  exact fun p hp => ((mem_capH_iffθ hP).1 hp).2 s hs

/-- If `capHθ h` touches all four lines `l(ω, h ω)`, `l(π/2, h (π/2))`, `l(ω, h ω - 1)`,
`l(π/2, h (π/2) - 1)` and `h ω = h (π/2) = 1`, then it is a polygon cap. -/
theorem isPolyCap_capHθ {h : ℝ → ℝ} (h1 : h (al θ ω) = 1) (h2 : h (π / 2) = 1)
    (htop : ∀ s ∈ fanθFin θ ω, ∃ p ∈ capHθ θ ω Θ h, ⟪p, u s⟫ = h s)
    (hbot : ∀ s ∈ fanθFin θ ω, ∃ p ∈ capHθ θ ω Θ h, ⟪p, u s⟫ = h s - 1) :
    IsPolyCapθ θ ω Θ (capHθ θ ω Θ h) := by
  obtain ⟨p₀, hp₀, -⟩ := htop (al θ ω) (al_mem_fanθFin θ ω)
  have hne : (capHθ θ ω Θ h).Nonempty := ⟨p₀, hp₀⟩
  have hcomp := isCompact_capHθ hP h
  have hsup : ∀ s ∈ fanθFin θ ω, supportFn (capHθ θ ω Θ h) s = h s := by
    intro s hs
    refine le_antisymm (supportFn_capH_leθ hP h (mem_diamondθFin_of_fan hs) hne) ?_
    obtain ⟨p, hp, hps⟩ := htop s hs
    exact hps ▸ le_supportFn hcomp hp s
  have hsupb : ∀ s ∈ fanθFin θ ω, supportFn (capHθ θ ω Θ h) (s + π) = -(h s - 1) := by
    intro s hs
    refine le_antisymm ?_ ?_
    · rw [supportFn_le_iff hcomp hne]
      intro p hp
      rw [u_add_pi, inner_neg_right, neg_le_neg_iff]
      exact ((mem_capH_iffθ hP).1 hp).1 s hs
    · obtain ⟨p, hp, hps⟩ := hbot s hs
      have := le_supportFn hcomp hp (s + π)
      rwa [u_add_pi, inner_neg_right, hps] at this
  have hω' : supportFn (capHθ θ ω Θ h) (al θ ω + π) = 0 := by
    rw [hsupb _ (al_mem_fanθFin θ ω), h1]; ring
  have hπ' : supportFn (capHθ θ ω Θ h) (3 * π / 2) = 0 := by
    have e : 3 * π / 2 = π / 2 + π := by ring
    rw [e, hsupb _ (pi_div_two_mem_fanθFin θ ω), h2]; ring
  have hsubD : ∀ s ∈ diamondθFin θ ω Θ, s ∈ capN θ ω := fun s hs =>
    capJ_subset_capN (diamondθ_subset_capJ hP.angles hP.setup.ω_pos.le (mem_diamondθFin.1 hs))
  have hkey : ∀ (S : Set ℝ), (∀ s ∈ diamondθFin θ ω Θ, s ∈ S) → al θ ω + π ∈ S →
      3 * π / 2 ∈ S → (⋂ s ∈ S, hpLe s (supportFn (capHθ θ ω Θ h) s)) ⊆ capHθ θ ω Θ h := by
    intro S hSD hSω hSπ p hp
    rw [mem_iInter₂] at hp
    refine (mem_capH_iffθ hP).2 ⟨fun s hs => ?_, fun s hs => ?_⟩
    · rcases mem_fanθFin.1 hs with rfl | rfl
      · have := hp _ hSω
        rw [hpLe, mem_ofPred_eq, hω', u_add_pi, inner_neg_right] at this
        rw [h1]; linarith
      · have := hp _ hSπ
        rw [hpLe, mem_ofPred_eq, hπ', show 3 * π / 2 = π / 2 + π by ring, u_add_pi,
          inner_neg_right] at this
        rw [h2]; linarith
    · have := hp s (hSD s hs)
      rw [hpLe, mem_ofPred_eq] at this
      exact this.trans (supportFn_capH_leθ hP h hs hne)
  refine ⟨⟨convex_capHθ hP h, hcomp, hne, by rw [hsup _ (al_mem_fanθFin θ ω), h1],
    by rw [hsup _ (pi_div_two_mem_fanθFin θ ω), h2], hω', hπ', ?_⟩, ?_⟩
  · refine subset_antisymm (fun p hp => mem_iInter₂.2 fun s _ => le_supportFn hcomp hp s)
      (hkey (capN θ ω) hsubD (Or.inr (by simp)) (Or.inr (by simp)))
  · refine subset_antisymm (fun p hp => mem_iInter₂.2 fun s _ => le_supportFn hcomp hp s)
      (hkey (polyCapAnglesθ θ ω Θ) (fun s hs => Or.inl (mem_diamondθFin.1 hs))
        (Or.inr (by simp)) (Or.inr (by simp)))

end CapH

/-! ## The graphs of a polygon cap -/

section CapGraph

variable (hP : PolySetupθ θ ω Θ) {K : Set ℝ²}

include hP in
lemma capH_eq_iInter_polyCapAnglesθ (hX : IsCapθ θ ω K) :
    capHθ θ ω Θ (supportFn K) = ⋂ s ∈ polyCapAnglesθ θ ω Θ, hpLe s (supportFn K s) := by
  have e1 : ∀ p : ℝ², p ∈ hpLe (al θ ω + π) (supportFn K (al θ ω + π)) ↔
      supportFn K (al θ ω) - 1 ≤ ⟪p, u (al θ ω)⟫ := by
    intro p
    rw [hpLe, mem_ofPred_eq, hX.supp_end_pi, u_add_pi, inner_neg_right, hX.supp_end]
    constructor <;> intro h <;> linarith
  have e2 : ∀ p : ℝ², p ∈ hpLe (3 * π / 2) (supportFn K (3 * π / 2)) ↔
      supportFn K (π / 2) - 1 ≤ ⟪p, u (π / 2)⟫ := by
    intro p
    rw [hpLe, mem_ofPred_eq, hX.supp_floor, u_three_pi_div_two, inner_neg_right,
      hX.supp_top]
    constructor <;> intro h <;> linarith
  ext p
  rw [mem_capH_iffθ hP]
  simp only [polyCapAnglesθ, mem_iInter₂, mem_union, mem_insert_iff, mem_singleton_iff,
    ← coe_diamondθFin, Finset.mem_coe]
  constructor
  · rintro ⟨hlow, hup⟩ s hs
    rcases hs with hs | hs | hs
    · exact hup s hs
    · subst hs; exact (e1 p).2 (hlow _ (al_mem_fanθFin θ ω))
    · subst hs; exact (e2 p).2 (hlow _ (pi_div_two_mem_fanθFin θ ω))
  · intro hp
    refine ⟨fun s hs => ?_, fun s hs => hp s (Or.inl hs)⟩
    rcases mem_fanθFin.1 hs with hs' | hs'
    · rw [hs']; exact (e1 p).1 (hp _ (Or.inr (Or.inl rfl)))
    · rw [hs']; exact (e2 p).1 (hp _ (Or.inr (Or.inr rfl)))

include hP in
lemma capH_supportFnθ (hK : IsPolyCapθ θ ω Θ K) : capHθ θ ω Θ (supportFn K) = K :=
  (capH_eq_iInter_polyCapAnglesθ hP hK.1).trans hK.2.symm

variable (hK : IsPolyCapθ θ ω Θ K)
include hP hK

/-- The cap lies left of `V_R`. -/
lemma posU_subset_Iioθ : posUθ θ ω Θ (supportFn K) ⊆ Iio (cornerR θ K 0) := by
  have hmem : ∀ x ∈ posUθ θ ω Θ (supportFn K), x ≤ cornerR θ K 0 := by
    intro x hx
    have hx' : floorFθ θ ω (supportFn K) x < roofUθ θ ω Θ (supportFn K) x := hx
    set y := (floorFθ θ ω (supportFn K) x + roofUθ θ ω Θ (supportFn K) x) / 2 with hy
    have hp : pt x y ∈ capHθ θ ω Θ (supportFn K) := by
      constructor <;> simp only [pt_zero, pt_one, hy] <;> linarith
    rw [capH_supportFnθ hP hK] at hp
    have := hK.1.coord_le_cornerR hP.setup hp
    rwa [pt_zero] at this
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_posUθ (θ := θ) (ω := ω) (Θ := Θ)
    (supportFn K)) x hx
  have : x + δ / 2 ∈ posUθ θ ω Θ (supportFn K) := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq]
    rw [show x + δ / 2 - x = δ / 2 by ring, abs_of_pos (by linarith)]
    linarith
  have := hmem _ this
  exact lt_of_lt_of_le (by linarith) this

/-- The niche lives strictly between the two corners `V_L` and `V_R` (Lemma 5.5.3). -/
lemma posR_subset_Iooθ :
    posRθ θ ω Θ hP.nonempty (supportFn K) ⊆ Ioo (cornerL θ ω K 0) (cornerR θ K 0) := by
  intro x hx
  have hx' : floorFθ θ ω (supportFn K) x < roofRθ θ Θ hP.nonempty (supportFn K) x := hx
  rw [roofRθ, Finset.lt_sup'_iff] at hx'
  obtain ⟨t, ht, hmin⟩ := hx'
  set m := min (lineFn (al θ t) (supportFn K (al θ t) - 1) x)
    (lineFn (be t) (supportFn K (be t) - 1) x) with hm
  set y := (floorFθ θ ω (supportFn K) x + m) / 2 with hy
  have hm1 := min_le_left (lineFn (al θ t) (supportFn K (al θ t) - 1) x)
    (lineFn (be t) (supportFn K (be t) - 1) x)
  have hm2 := min_le_right (lineFn (al θ t) (supportFn K (al θ t) - 1) x)
    (lineFn (be t) (supportFn K (be t) - 1) x)
  have hlo : floorFθ θ ω (supportFn K) ((pt x y) 0) < (pt x y) 1 := by
    simp only [pt_zero, pt_one, hy]; linarith
  have hhi1 : (pt x y) 1 < lineFn (al θ t) (supportFn K (al θ t) - 1) ((pt x y) 0) := by
    simp only [pt_zero, pt_one, hy]; linarith
  have hhi2 : (pt x y) 1 < lineFn (be t) (supportFn K (be t) - 1) ((pt x y) 0) := by
    simp only [pt_zero, pt_one, hy]; linarith
  rw [floorF_lt_iffθ hP, forall_fanFinθ, hK.1.supp_end, hK.1.supp_top, sub_self,
    inner_u_pi_div_two] at hlo
  rw [lt_lineFn_iff (hP.sin_al_pos ht)] at hhi1
  rw [lt_lineFn_iff (hP.sin_be_pos ht)] at hhi2
  obtain ⟨ht0, htω⟩ := hP.mem_Θ ht
  have hs := hP.setup
  constructor
  · have := hK.1.cornerL_lt hs ⟨ht0.le, htω.le⟩ ht0 hlo.1 hhi2.le
    rwa [pt_zero] at this
  · have := hK.1.lt_cornerR hs ⟨ht0.le, htω.le⟩ (htω.trans_le hs.ω_le) hlo.2 hhi1.le
    rwa [pt_zero] at this

/-- A point of the cap of positive height and positive `u_α(ω)`-coordinate witnesses
`x ∈ I`. -/
lemma mem_posU_of_memθ {p : ℝ²} (hp : p ∈ K) (hy : 0 < p 1) (hu : 0 < ⟪p, u (al θ ω)⟫) :
    p 0 ∈ posUθ θ ω Θ (supportFn K) := by
  have hlow : floorFθ θ ω (supportFn K) (p 0) < p 1 := by
    rw [floorF_lt_iffθ hP, forall_fanFinθ, hK.1.supp_end, hK.1.supp_top]
    refine ⟨by linarith, ?_⟩
    rw [inner_u_pi_div_two]
    linarith
  have hup : p 1 ≤ roofUθ θ ω Θ (supportFn K) (p 0) := by
    rw [← capH_supportFnθ hP hK] at hp
    exact hp.2
  exact lt_of_lt_of_le hlow hup

/-- Between the two corners the cap has positive height: `(V_L, V_R) ⊆ I`. -/
lemma Ioo_subset_posUθ :
    Ioo (cornerL θ ω K 0) (cornerR θ K 0) ⊆ posUθ θ ω Θ (supportFn K) := by
  have hs := hP.setup
  have hA : cornerR θ K ∈ K := hK.1.cornerR_mem hs
  have hC : cornerL θ ω K ∈ K := hK.1.cornerL_mem hs
  have hAy : cornerR θ K 1 = 0 := cornerR_one θ K
  have hAu : 0 ≤ ⟪cornerR θ K, u (al θ ω)⟫ := (hK.1.subset_fanθ hA).2
  have hCy : 0 ≤ cornerL θ ω K 1 := (hK.1.subset_fanθ hC).1
  have hCu : ⟪cornerL θ ω K, u (al θ ω)⟫ = 0 := inner_cornerL_u_al θ ω K
  obtain ⟨pT, hpT, hpT1⟩ := exists_supportFn_eq hK.1.isCompact hK.1.nonempty (π / 2)
  obtain ⟨pR, hpR, hpR1⟩ := exists_supportFn_eq hK.1.isCompact hK.1.nonempty (al θ ω)
  rw [hK.1.supp_top, inner_u_pi_div_two] at hpT1
  rw [hK.1.supp_end] at hpR1
  set m : ℝ² := (2⁻¹ : ℝ) • pT + (2⁻¹ : ℝ) • pR with hm_def
  have hm : m ∈ K := hK.1.convex hpT hpR (by norm_num) (by norm_num) (by norm_num)
  have hmy : 0 < m 1 := by
    have : (0 : ℝ) ≤ pR 1 := (hK.1.subset_fanθ hpR).1
    rw [hm_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hpT1]
    linarith
  have hmu : 0 < ⟪m, u (al θ ω)⟫ := by
    have : (0 : ℝ) ≤ ⟪pT, u (al θ ω)⟫ := (hK.1.subset_fanθ hpT).2
    rw [hm_def, inner_add_left, real_inner_smul_left, real_inner_smul_left, hpR1]
    linarith
  have hmA : m 0 ≤ cornerR θ K 0 := hK.1.coord_le_cornerR hs hm
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  rcases le_or_gt (m 0) x with hcase | hcase
  · -- between `m` and the right corner
    have hden : 0 < cornerR θ K 0 - m 0 := by linarith
    set l := (cornerR θ K 0 - x) / (cornerR θ K 0 - m 0) with hl
    have hl0 : 0 < l := div_pos (by linarith) hden
    have hl1 : l ≤ 1 := (div_le_one hden).2 (by linarith)
    have hp : l • m + (1 - l) • cornerR θ K ∈ K :=
      hK.1.convex hm hA hl0.le (by linarith) (by ring)
    have hpx : (l • m + (1 - l) • cornerR θ K) 0 = x := by
      have hkey : l * (m 0 - cornerR θ K 0) = x - cornerR θ K 0 := by
        rw [hl, div_mul_eq_mul_div, div_eq_iff (ne_of_gt hden)]
        ring
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      linear_combination hkey
    have hpy : 0 < (l • m + (1 - l) • cornerR θ K) 1 := by
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hAy]
      have := mul_pos hl0 hmy
      nlinarith
    have hpu : 0 < ⟪l • m + (1 - l) • cornerR θ K, u (al θ ω)⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have h1 := mul_pos hl0 hmu
      have h2 : 0 ≤ (1 - l) * ⟪cornerR θ K, u (al θ ω)⟫ := mul_nonneg (by linarith) hAu
      linarith
    have := mem_posU_of_memθ hP hK hp hpy hpu
    rwa [hpx] at this
  · -- between the left corner and `m`
    have hden : 0 < m 0 - cornerL θ ω K 0 := by linarith
    set l := (x - cornerL θ ω K 0) / (m 0 - cornerL θ ω K 0) with hl
    have hl0 : 0 < l := div_pos (by linarith) hden
    have hl1 : l ≤ 1 := (div_le_one hden).2 (by linarith)
    have hp : l • m + (1 - l) • cornerL θ ω K ∈ K :=
      hK.1.convex hm hC hl0.le (by linarith) (by ring)
    have hpx : (l • m + (1 - l) • cornerL θ ω K) 0 = x := by
      have hkey : l * (m 0 - cornerL θ ω K 0) = x - cornerL θ ω K 0 := by
        rw [hl, div_mul_eq_mul_div, div_eq_iff (ne_of_gt hden)]
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      linear_combination hkey
    have hpy : 0 < (l • m + (1 - l) • cornerL θ ω K) 1 := by
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      have h1 := mul_pos hl0 hmy
      have h2 : 0 ≤ (1 - l) * cornerL θ ω K 1 := mul_nonneg (by linarith) hCy
      linarith
    have hpu : 0 < ⟪l • m + (1 - l) • cornerL θ ω K, u (al θ ω)⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hCu]
      have h1 := mul_pos hl0 hmu
      linarith
    have := mem_posU_of_memθ hP hK hp hpy hpu
    rwa [hpx] at this

/-- `J ⊆ I`: the niche lies over the cap. -/
lemma posR_subset_posUθ :
    posRθ θ ω Θ hP.nonempty (supportFn K) ⊆ posUθ θ ω Θ (supportFn K) :=
  (posR_subset_Iooθ hP hK).trans (Ioo_subset_posUθ hP hK)

end CapGraph

/-! ## Finiteness, translation, and Lemma 6.5.2 -/

section Translate

variable (hP : PolySetupθ θ ω Θ)
include hP

lemma volume_capH_ne_topθ (h : ℝ → ℝ) : volume (capHθ θ ω Θ h) ≠ ⊤ := by
  have e : ∫⁻ x, ENNReal.ofReal (roofUθ θ ω Θ h x - floorFθ θ ω h x) =
      ENNReal.ofReal (∫ x, max (roofUθ θ ω Θ h x - floorFθ θ ω h x) 0) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_posPart_Uθ hP h)
      (Eventually.of_forall fun x => le_max_right _ _)]
    exact lintegral_congr fun x => ofReal_eq_ofReal_max_zero _
  rw [capHθ, volume_between_Icc (continuous_floorFθ h).measurable (continuous_roofUθ h).measurable, e]
  exact ENNReal.ofReal_ne_top

lemma volume_nicheH_ne_topθ (h : ℝ → ℝ) : volume (nicheHθ θ ω Θ hP.nonempty h) ≠ ⊤ := by
  have e : ∫⁻ x, ENNReal.ofReal (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) =
      ENNReal.ofReal (∫ x, max (roofRθ θ Θ hP.nonempty h x - floorFθ θ ω h x) 0) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_posPart_Rθ hP h)
      (Eventually.of_forall fun x => le_max_right _ _)]
    exact lintegral_congr fun x => ofReal_eq_ofReal_max_zero _
  rw [nicheHθ, volume_between_Ico (continuous_floorFθ h).measurable
    (continuous_roofRθ hP.nonempty h).measurable, e]
  exact ENNReal.ofReal_ne_top

lemma capH_transHθ (h : ℝ → ℝ) (w : ℝ²) :
    capHθ θ ω Θ (transH h w) = (fun p => p - w) ⁻¹' capHθ θ ω Θ h := by
  ext p
  rw [mem_preimage, mem_capH_iffθ hP, mem_capH_iffθ hP]
  simp only [transH, inner_sub_left]
  constructor
  · rintro ⟨hlow, hup⟩
    exact ⟨fun s hs => by linarith [hlow s hs], fun s hs => by linarith [hup s hs]⟩
  · rintro ⟨hlow, hup⟩
    exact ⟨fun s hs => by linarith [hlow s hs], fun s hs => by linarith [hup s hs]⟩

lemma nicheH_transHθ (h : ℝ → ℝ) (w : ℝ²) :
    nicheHθ θ ω Θ hP.nonempty (transH h w) = (fun p => p - w) ⁻¹' nicheHθ θ ω Θ hP.nonempty h := by
  ext p
  rw [mem_preimage, mem_nicheH_iffθ hP, mem_nicheH_iffθ hP]
  simp only [transH, inner_sub_left]
  constructor
  · rintro ⟨hlow, t, ht, h1, h2⟩
    exact ⟨fun s hs => by linarith [hlow s hs], t, ht, by linarith, by linarith⟩
  · rintro ⟨hlow, t, ht, h1, h2⟩
    exact ⟨fun s hs => by linarith [hlow s hs], t, ht, by linarith, by linarith⟩

theorem areaH_transHθ (h : ℝ → ℝ) (w : ℝ²) :
    areaHθ θ ω Θ hP.nonempty (transH h w) = areaHθ θ ω Θ hP.nonempty h := by
  rw [areaH_eqθ hP, areaH_eqθ hP, capH_transHθ hP, nicheH_transHθ hP, measureReal_preimage_sub,
    measureReal_preimage_sub]

/-- **Lemma 6.5.2** (Baek's Proposition 3.3.7). -/
theorem areaH_le_areaH_supportFnθ {h : ℝ → ℝ} (h1 : h (al θ ω) = 1) (h2 : h (π / 2) = 1)
    (hX : IsPolyCapθ θ ω Θ (capHθ θ ω Θ h)) :
    areaHθ θ ω Θ hP.nonempty h ≤ areaHθ θ ω Θ hP.nonempty (supportFn (capHθ θ ω Θ h)) := by
  set k := supportFn (capHθ θ ω Θ h) with hk
  have hk_le : ∀ s ∈ diamondθFin θ ω Θ, k s ≤ h s := fun s hs =>
    supportFn_capH_leθ hP h hs hX.1.nonempty
  have hk_fan : ∀ s ∈ fanθFin θ ω, h s = k s := by
    intro s hs
    rcases mem_fanθFin.1 hs with hs' | hs' <;> rw [hs', hk]
    · rw [h1, hX.1.supp_end]
    · rw [h2, hX.1.supp_top]
  have hcap : capHθ θ ω Θ k = capHθ θ ω Θ h := capH_supportFnθ hP hX
  have hniche : nicheHθ θ ω Θ hP.nonempty k ⊆ nicheHθ θ ω Θ hP.nonempty h :=
    nicheH_monoθ hP hk_le fun s hs => hk_fan s hs
  rw [areaH_eqθ hP, areaH_eqθ hP, hcap]
  have := measureReal_mono hniche (volume_nicheH_ne_topθ hP h)
  linarith

end Translate

/-! ## Lemma 6.5.3: pushing one line keeps a cap translate -/

section Push

variable (hP : PolySetupθ θ ω Θ) {K : Set ℝ²}
include hP

omit hP in
lemma erase_nonemptyθ (hP : PolySetupθ θ ω Θ) (t : ℝ) :
    ((diamondθFin θ ω Θ).erase t).Nonempty := by
  obtain ⟨t₁, ht₁⟩ := hP.nonempty
  by_cases h : al θ t₁ = t
  · refine ⟨be t₁, Finset.mem_erase.2 ⟨?_, be_mem_diamondθFin ht₁⟩⟩
    rw [← h]
    exact hP.be_ne_al ht₁ ht₁
  · exact ⟨al θ t₁, Finset.mem_erase.2 ⟨h, al_mem_diamondθFin ht₁⟩⟩

/-- With `σ(t) > 0` the pushed line still touches the pushed cap. -/
theorem exists_top_point_pushθ (_hK : IsPolyCapθ θ ω Θ K) {t : ℝ} (ht : t ∈ diamondθFin θ ω Θ)
    (hσ : 0 < sigmaHθ θ ω Θ (supportFn K) t) :
    ∃ δ > 0, ∀ ε ∈ Ioc 0 δ, ∃ p ∈ capHθ θ ω Θ (pushH (supportFn K) t ε),
      ⟪p, u t⟫ = supportFn K t + ε := by
  set h := supportFn K with hh
  have hsin := hP.sin_pos ht
  -- a non-tie point where the `t`-line is active and the cap has positive height
  have hAvol : volume (actUθ θ ω Θ h t ∩ posUθ θ ω Θ h) ≠ 0 := by
    intro h0
    rw [sigmaHθ, measureReal_def, h0] at hσ
    simp at hσ
  have hne : ((actUθ θ ω Θ h t ∩ posUθ θ ω Θ h) \ tieAllθ θ ω Θ h).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    exact hAvol (measure_mono_null (sdiff_eq_empty.1 hemp) (volume_tieAllθ hP h))
  obtain ⟨x₀, ⟨hx₀U, hx₀P⟩, hx₀T⟩ := hne
  have hactive : roofUθ θ ω Θ h x₀ = lineFn t (h t) x₀ := hx₀U
  have hpos : floorFθ θ ω h x₀ < roofUθ θ ω Θ h x₀ := hx₀P
  have hgap : ∀ s ∈ diamondθFin θ ω Θ, s ≠ t → lineFn t (h t) x₀ < lineFn s (h s) x₀ := by
    intro s hs hst
    refine lt_of_le_of_ne ?_ (lineFn_ne_00θ hx₀T ht hs (Ne.symm hst))
    rw [← hactive, roofUθ]
    exact Finset.inf'_le _ hs
  set δ := ((diamondθFin θ ω Θ).erase t).inf' (erase_nonemptyθ hP t)
    (fun s => lineFn s (h s) x₀ - lineFn t (h t) x₀) * sin t with hδ
  have hδpos : 0 < δ := by
    refine mul_pos ?_ hsin
    rw [show (0 : ℝ) = (0 : ℝ) from rfl, Finset.lt_inf'_iff]
    intro s hs
    obtain ⟨hst, hsD⟩ := Finset.mem_erase.1 hs
    linarith [hgap s hsD hst]
  refine ⟨δ, hδpos, fun ε hε => ?_⟩
  obtain ⟨hε0, hεδ⟩ := hε
  set p : ℝ² := pt x₀ (lineFn t (h t + ε) x₀) with hp
  have hp0 : p 0 = x₀ := by rw [hp, pt_zero]
  have hp1 : p 1 = lineFn t (h t) x₀ + ε / sin t := by
    rw [hp, pt_one, lineFn_add]
  refine ⟨p, (mem_capH_iffθ hP).2 ⟨fun s hs => ?_, fun s hs => ?_⟩, ?_⟩
  · -- lower constraints
    rw [← lineFn_le_iff (hP.sin_pos_fan hs), hp0, hp1]
    by_cases hst : s = t
    · subst hst
      rw [pushH_apply, if_pos rfl, show h s + ε - 1 = (h s - 1) + ε by ring, lineFn_add]
      have : lineFn s (h s - 1) x₀ ≤ lineFn s (h s) x₀ :=
        lineFn_mono (hP.sin_pos_fan hs) (by linarith) x₀
      linarith
    · rw [pushH_apply, if_neg hst, add_zero]
      have h1 : lineFn s (h s - 1) x₀ ≤ floorFθ θ ω h x₀ :=
        Finset.le_sup' (fun s => lineFn s (h s - 1) x₀) hs
      have h2 : 0 ≤ ε / sin t := div_nonneg hε0.le hsin.le
      rw [hactive] at hpos
      linarith
  · -- upper constraints
    rw [← le_lineFn_iff (hP.sin_pos hs), hp0, hp1]
    by_cases hst : s = t
    · subst hst
      rw [pushH_apply, if_pos rfl, show h s + ε = h s + ε by rfl, lineFn_add]
    · rw [pushH_apply, if_neg hst, add_zero]
      have hle : ε / sin t ≤ lineFn s (h s) x₀ - lineFn t (h t) x₀ := by
        rw [div_le_iff₀ hsin]
        refine hεδ.trans ?_
        rw [hδ]
        exact mul_le_mul_of_nonneg_right
          (Finset.inf'_le _ (Finset.mem_erase.2 ⟨hst, hs⟩)) hsin.le
      linarith
  · rw [inner_u_decomp, hp, pt_zero, pt_one, lineFn, div_mul_cancel₀ _ hsin.ne']
    ring

/-! ### The top point `C` and the corners `V_R`, `V_L` -/

omit hP in
lemma inner_topC_pi_div_two (θ ω : ℝ) : ⟪topC θ ω, u (π / 2)⟫ = 1 := by
  rw [inner_u_pi_div_two]; simp [topC]

omit hP in
lemma tan_half_eps_pos (hs : Setup θ ω) (hlt : ω < θ) : 0 < tan ((θ - ω) / 2) :=
  tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith [hs.θ_le, hs.ω_pos])

omit hP in
/-- With `ω < θ`, a cap containing `C` has `⟪V_R, u_{α(ω)}⟫ > 0`. -/
lemma inner_cornerR_u_al_pos (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K)
    (hC : topC θ ω ∈ K) : 0 < ⟪cornerR θ K, u (al θ ω)⟫ := by
  rw [inner_cornerR_u_al, cornerR_zero]
  have h1 := le_supportFn hK.isCompact hC (al θ 0)
  rw [inner_u_al] at h1
  simp only [topC, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_zero, one_mul] at h1
  have := tan_half_eps_pos hs hlt
  have hsθ := hs.sin_pos
  have hcθ := hs.cos_nonneg
  have hsε : 0 < sin (θ - ω) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.θ_lt_pi, hs.ω_pos])
  have hpos : 0 < supportFn K (al θ 0) := by nlinarith [mul_pos this hsθ]
  exact mul_pos (div_pos hpos hsθ) hsε

omit hP in
/-- With `ω < θ`, a cap containing `C` has `V_L` strictly above the floor. -/
lemma cornerL_one_pos (hs : Setup θ ω) (hlt : ω < θ) (hK : IsCapθ θ ω K)
    (hC : topC θ ω ∈ K) : 0 < cornerL θ ω K 1 := by
  have e0 := inner_cornerL_u_al θ ω K
  rw [inner_u_al, cornerL_zero] at e0
  have h1 := le_supportFn hK.isCompact hC (be ω)
  rw [inner_u_be] at h1
  simp only [topC, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul] at h1
  have hsθ := hs.sin_pos
  have hcε := hs.cos_ε_pos
  have hsε : 0 < sin (θ - ω) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.θ_lt_pi, hs.ω_pos])
  -- `⟪C, u_{β(ω)}⟫ = cos(ω + ε/2) / cos(ε/2) > 0`
  have hc2 : 0 < cos ((θ - ω) / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [hs.θ_le, hs.ω_pos]⟩
  have hcsum : 0 < cos (ω + (θ - ω) / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hs.ω_pos], by linarith [hs.θ_le]⟩
  rw [cos_add] at hcsum
  rw [tan_eq_sin_div_cos] at h1
  have hb : 0 < supportFn K (be ω) := by
    have e : -(sin ((θ - ω) / 2) / cos ((θ - ω) / 2) * sin ω) + cos ω =
        (cos ω * cos ((θ - ω) / 2) - sin ω * sin ((θ - ω) / 2)) / cos ((θ - ω) / 2) := by
      field_simp; ring
    rw [e] at h1
    exact lt_of_lt_of_le (div_pos hcsum hc2) h1
  -- solve `⟪V_L, u_{α(ω)}⟫ = 0` for the height of `V_L`
  have e1 : cos (θ - ω) * (sin θ * cornerL θ ω K 1 - supportFn K (be ω) * sin (θ - ω)) = 0 := by
    field_simp at e0; linarith
  have key : sin θ * cornerL θ ω K 1 = supportFn K (be ω) * sin (θ - ω) := by
    rcases mul_eq_zero.1 e1 with h | h
    · exact absurd h hcε.ne'
    · linarith
  have : 0 < sin θ * cornerL θ ω K 1 := by rw [key]; positivity
  exact pos_of_mul_pos_right this hsθ.le

/-- Points of the cap stay in the pushed cap provided they are high enough in direction
`u_t`. -/
lemma mem_capH_pushθ (hK : IsPolyCapθ θ ω Θ K) {t ε : ℝ} (hε0 : 0 ≤ ε) {p : ℝ²} (hp : p ∈ K)
    (hlow : t ∈ fanθFin θ ω → ε ≤ ⟪p, u t⟫) :
    p ∈ capHθ θ ω Θ (pushH (supportFn K) t ε) := by
  have h1 : ∀ s ∈ fanθFin θ ω, supportFn K s = 1 := by
    intro s hs
    rcases mem_fanθFin.1 hs with hs' | hs' <;> rw [hs']
    exacts [hK.1.supp_end, hK.1.supp_top]
  refine (mem_capH_iffθ hP).2 ⟨fun s hs => ?_, fun s hs => ?_⟩
  · rw [pushH_apply]
    by_cases hst : s = t
    · subst hst
      rw [if_pos rfl, h1 s hs]
      have := hlow hs
      linarith
    · rw [if_neg hst, add_zero, h1 s hs, sub_self]
      rcases mem_fanθFin.1 hs with hs' | hs' <;> rw [hs']
      · exact (hK.1.subset_fanθ hp).2
      · rw [inner_u_pi_div_two]; exact (hK.1.subset_fanθ hp).1
  · rw [pushH_apply]
    have := hK.1.inner_le hp s
    by_cases hst : s = t
    · rw [if_pos hst]; linarith
    · rw [if_neg hst]; linarith

/-- **Lemma 6.5.3** (Baek's Lemma 3.4.8), with Lemma 6.5.2: after pushing the `t`-line out by
a small `η > 0` we still get a polygon cap (up to translation), whose area functional dominates
`A_Θ(h⁺)`. -/
theorem exists_isPolyCap_pushθ (hK : IsPolyCapθ θ ω Θ K) (hC : topC θ ω ∈ K) {t : ℝ}
    (ht : t ∈ diamondθFin θ ω Θ) (hσ : 0 < sigmaHθ θ ω Θ (supportFn K) t) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∃ K₀, IsPolyCapθ θ ω Θ K₀ ∧
      areaHθ θ ω Θ hP.nonempty (pushH (supportFn K) t ε) ≤ polyAreaθ θ ω Θ K₀ := by
  set h := supportFn K with hh
  have hset := hP.setup
  have hfan1 : ∀ s ∈ fanθFin θ ω, h s = 1 := by
    intro s hs
    rcases mem_fanθFin.1 hs with hs' | hs' <;> rw [hs', hh]
    exacts [hK.1.supp_end, hK.1.supp_top]
  -- two distinct fan normals force `ω < θ`
  have hfan2 : ∀ s ∈ fanθFin θ ω, ∀ s' ∈ fanθFin θ ω, s ≠ s' → ω < θ := by
    intro s hs s' hs' hne
    refine lt_of_le_of_ne hset.ω_le fun hωθ => hne ?_
    have : al θ ω = π / 2 := by rw [hωθ]; simp only [al]; ring
    rcases mem_fanθFin.1 hs with rfl | rfl <;> rcases mem_fanθFin.1 hs' with rfl | rfl <;>
      simp [this]
  obtain ⟨δ₀, hδ₀, htop⟩ := exists_top_point_pushθ hP hK ht hσ
  set c : ℝ := if ω < θ then min ⟪cornerR θ K, u (al θ ω)⟫ (cornerL θ ω K 1) else 1 with hc
  have hcpos : 0 < c := by
    rw [hc]
    split_ifs with hlt
    · exact lt_min (inner_cornerR_u_al_pos hset hlt hK.1 hC) (cornerL_one_pos hset hlt hK.1 hC)
    · exact one_pos
  refine ⟨min δ₀ (min 1 c), lt_min hδ₀ (lt_min one_pos hcpos), fun ε hε => ?_⟩
  obtain ⟨hε0, hεlt⟩ := hε
  have hεδ₀ : ε ≤ δ₀ := le_of_lt (lt_of_lt_of_le hεlt (min_le_left _ _))
  have hε1 : ε ≤ 1 := le_of_lt (lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _)))
  have hεc : ε ≤ c := le_of_lt (lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_right _ _)))
  have hεR : ω < θ → ε ≤ ⟪cornerR θ K, u (al θ ω)⟫ := fun hlt => by
    rw [hc, if_pos hlt] at hεc; exact hεc.trans (min_le_left _ _)
  have hεL : ω < θ → ε ≤ cornerL θ ω K 1 := fun hlt => by
    rw [hc, if_pos hlt] at hεc; exact hεc.trans (min_le_right _ _)
  set hplus := pushH h t ε with hplus_def
  -- (A): the two upper fan lines are touched
  have hA : ∀ s ∈ fanθFin θ ω, ∃ p ∈ capHθ θ ω Θ hplus, ⟪p, u s⟫ = hplus s := by
    intro s hs
    by_cases hst : s = t
    · subst hst
      obtain ⟨p, hp, hps⟩ := htop ε ⟨hε0, hεδ₀⟩
      exact ⟨p, hp, by rw [hps, hplus_def, pushH_apply, if_pos rfl]⟩
    · refine ⟨topC θ ω, mem_capH_pushθ hP hK hε0.le hC fun htf => ?_, ?_⟩
      · rcases mem_fanθFin.1 htf with ht' | ht' <;> rw [ht']
        · rw [inner_topC_u_al hset]; exact hε1
        · rw [inner_topC_pi_div_two]; exact hε1
      · rw [hplus_def, pushH_apply, if_neg hst, add_zero]
        rw [hfan1 s hs]
        rcases mem_fanθFin.1 hs with hs' | hs' <;> rw [hs']
        · exact inner_topC_u_al hset
        · exact inner_topC_pi_div_two θ ω
  -- (B): the two lower fan lines are touched
  have hB : ∀ s ∈ fanθFin θ ω, ∃ p ∈ capHθ θ ω Θ hplus, ⟪p, u s⟫ = hplus s - 1 := by
    intro s hs
    by_cases hst : s = t
    · -- the pushed bottom line: take a point of `K` at height `ε` in direction `u_t`
      subst hst
      have hs1 : h s = 1 := hfan1 s hs
      obtain ⟨q₁, hq₁, hq₁s⟩ := exists_supportFn_eq hK.1.isCompact hK.1.nonempty s
      obtain ⟨q₀, hq₀, hq₀s⟩ : ∃ q ∈ K, ⟪q, u s⟫ = 0 := by
        rcases mem_fanθFin.1 hs with hs' | hs'
        · obtain ⟨q, hq, hqs⟩ :=
            exists_supportFn_eq hK.1.isCompact hK.1.nonempty (al θ ω + π)
          refine ⟨q, hq, ?_⟩
          rw [hs', ← neg_eq_zero, ← inner_neg_right, ← u_add_pi, hqs, hK.1.supp_end_pi]
        · obtain ⟨q, hq, hqs⟩ :=
            exists_supportFn_eq hK.1.isCompact hK.1.nonempty (3 * π / 2)
          refine ⟨q, hq, ?_⟩
          rw [hs', ← neg_eq_zero, ← inner_neg_right, ← u_three_pi_div_two, hqs,
            hK.1.supp_floor]
      set q := (1 - ε) • q₀ + ε • q₁ with hq_def
      have hqK : q ∈ K := hK.1.convex hq₀ hq₁ (by linarith) hε0.le (by ring)
      have hqs : ⟪q, u s⟫ = ε := by
        rw [hq_def, inner_add_left, real_inner_smul_left, real_inner_smul_left, hq₀s, hq₁s,
          ← hh, hs1]
        ring
      refine ⟨q, mem_capH_pushθ hP hK hε0.le hqK fun _ => by rw [hqs], ?_⟩
      rw [hplus_def, pushH_apply, if_pos rfl, hs1, hqs]
      ring
    · -- the other fan line is untouched: use the corresponding corner of `K`
      have hs1 : h s = 1 := hfan1 s hs
      have hlow : ∀ (p : ℝ²), p ∈ K → (t ∈ fanθFin θ ω → ε ≤ ⟪p, u t⟫) →
          ⟪p, u s⟫ = 0 → ∃ p ∈ capHθ θ ω Θ hplus, ⟪p, u s⟫ = hplus s - 1 := by
        intro p hpK hpt hps
        refine ⟨p, mem_capH_pushθ hP hK hε0.le hpK hpt, ?_⟩
        rw [hplus_def, pushH_apply, if_neg hst, add_zero, hs1, hps]
        ring
      rcases mem_fanθFin.1 hs with hs' | hs'
      · -- `s = α(ω)`: use the left corner `V_L`
        refine hlow (cornerL θ ω K) (hK.1.cornerL_mem hset) (fun htf => ?_) ?_
        · have hlt := hfan2 s hs t htf hst
          have hts : t = π / 2 := by
            rcases mem_fanθFin.1 htf with ht' | ht'
            · exact absurd (hs'.trans ht'.symm) hst
            · exact ht'
          rw [hts, inner_u_pi_div_two]
          exact hεL hlt
        · rw [hs']; exact inner_cornerL_u_al θ ω K
      · -- `s = π/2`: use the right corner `V_R`
        refine hlow (cornerR θ K) (hK.1.cornerR_mem hset) (fun htf => ?_) ?_
        · have hlt := hfan2 s hs t htf hst
          have hts : t = al θ ω := by
            rcases mem_fanθFin.1 htf with ht' | ht'
            · exact ht'
            · exact absurd (hs'.trans ht'.symm) hst
          rw [hts]
          exact hεR hlt
        · rw [hs', inner_u_pi_div_two, cornerR_one]
  -- translate so that the two widths are again `1`
  set a := hplus (al θ ω) - 1 with ha
  set b := hplus (π / 2) - 1 with hb
  set w : ℝ² := if ω < θ then !₂[(a - b * cos (θ - ω)) / sin (θ - ω), b] else !₂[0, b] with hw
  have hw1 : ⟪w, u (al θ ω)⟫ = a := by
    rw [inner_u_al, hw]
    split_ifs with hlt
    · have hsε : 0 < sin (θ - ω) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hset.θ_lt_pi, hset.ω_pos])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring
    · have hωθ : ω = θ := le_antisymm hset.ω_le (not_lt.1 hlt)
      have hal : al θ ω = π / 2 := by rw [hωθ]; simp only [al]; ring
      rw [show θ - ω = 0 by linarith]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sin_zero,
        cos_zero]
      rw [ha, hb, hal]
      ring
  have hw2 : ⟪w, u (π / 2)⟫ = b := by
    rw [inner_u_pi_div_two, hw]
    split_ifs <;> simp
  set h₀ := transH hplus (-w) with h₀_def
  have h₀_apply : ∀ s, h₀ s = hplus s - ⟪w, u s⟫ := by
    intro s
    rw [h₀_def, transH, inner_neg_left]
    ring
  have h₀ω : h₀ (al θ ω) = 1 := by rw [h₀_apply, hw1, ha]; ring
  have h₀π : h₀ (π / 2) = 1 := by rw [h₀_apply, hw2, hb]; ring
  have hmemiff : ∀ q : ℝ², q - w ∈ capHθ θ ω Θ h₀ ↔ q ∈ capHθ θ ω Θ hplus := by
    intro q
    rw [h₀_def, capH_transHθ hP, mem_preimage, sub_neg_eq_add, sub_add_cancel]
  have hA₀ : ∀ s ∈ fanθFin θ ω, ∃ p ∈ capHθ θ ω Θ h₀, ⟪p, u s⟫ = h₀ s := by
    intro s hs
    obtain ⟨q, hq, hqs⟩ := hA s hs
    exact ⟨q - w, (hmemiff q).2 hq, by rw [inner_sub_left, hqs, h₀_apply]⟩
  have hB₀ : ∀ s ∈ fanθFin θ ω, ∃ p ∈ capHθ θ ω Θ h₀, ⟪p, u s⟫ = h₀ s - 1 := by
    intro s hs
    obtain ⟨q, hq, hqs⟩ := hB s hs
    exact ⟨q - w, (hmemiff q).2 hq, by rw [inner_sub_left, hqs, h₀_apply]; ring⟩
  have hpoly : IsPolyCapθ θ ω Θ (capHθ θ ω Θ h₀) := isPolyCap_capHθ hP h₀ω h₀π hA₀ hB₀
  refine ⟨capHθ θ ω Θ h₀, hpoly, ?_⟩
  rw [polyAreaθ_eq_areaHθ hP hpoly.1]
  calc areaHθ θ ω Θ hP.nonempty hplus = areaHθ θ ω Θ hP.nonempty h₀ := by
        rw [h₀_def, areaH_transHθ hP]
    _ ≤ areaHθ θ ω Θ hP.nonempty (supportFn (capHθ θ ω Θ h₀)) :=
        areaH_le_areaH_supportFnθ hP h₀ω h₀π hpoly

/-- `τ(t) ≥ 0` for a polygon cap (uses Lemma 5.5.3 through `posRθ ⊆ posUθ`). -/
lemma tauH_nonnegθ (hK : IsPolyCapθ θ ω Θ K) {t : ℝ} (ht : t ∈ diamondθFin θ ω Θ) :
    0 ≤ tauHθ θ ω Θ hP.nonempty (supportFn K) t := by
  set h := supportFn K with hh
  have hsub : actFθ θ ω h t ∩ posRθ θ ω Θ hP.nonempty h ⊆ actFθ θ ω h t ∩ posUθ θ ω Θ h :=
    inter_subset_inter_right _ (posR_subset_posUθ hP hK)
  have hfin : volume (actFθ θ ω h t ∩ posUθ θ ω Θ h) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_posU_ne_topθ hP h) (measure_mono inter_subset_right)
  have h1 := measureReal_mono hsub hfin
  have h2 : (0 : ℝ) ≤ volume.real (actRθ θ Θ hP.nonempty h t ∩ posRθ θ ω Θ hP.nonempty h) :=
    measureReal_nonneg
  rw [tauHθ]
  exact div_nonneg (by linarith) (hP.sin_pos ht).le

/-- **Theorem 6.5.4** (Baek's Theorem 3.4.9), in graph form: a maximum polygon cap has
`σ = τ` on `Θ⋄`. -/
theorem IsMaxPolyCapθ.balanced (hK : IsMaxPolyCapθ θ ω Θ K) {t : ℝ} (ht : t ∈ diamondθFin θ ω Θ) :
    sigmaHθ θ ω Θ (supportFn K) t = tauHθ θ ω Θ hP.nonempty (supportFn K) t := by
  by_contra hne
  set h := supportFn K with hh
  obtain ⟨t', ht', hlt⟩ := exists_tauH_lt_sigmaHθ hP h ⟨t, ht, hne⟩
  have hτ : 0 ≤ tauHθ θ ω Θ hP.nonempty h t' := tauH_nonnegθ hP hK.1 ht'
  have hσ : 0 < sigmaHθ θ ω Θ h t' := lt_of_le_of_lt hτ hlt
  -- a positive derivative gives a strict increase for small `ε > 0`
  have hderiv := hasDerivAt_areaH_pushθ hP h ht'
  have hslope := hasDerivAt_iff_tendsto_slope.1 hderiv
  have hposd : (0 : ℝ) < sigmaHθ θ ω Θ h t' - tauHθ θ ω Θ hP.nonempty h t' := by linarith
  have hev := hslope.eventually_const_lt hposd
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₁, hδ₁, hball⟩ := hev
  obtain ⟨δ₂, hδ₂, hpoly⟩ := exists_isPolyCap_pushθ hP hK.1 hK.2.1 ht' hσ
  set ε := min δ₁ δ₂ / 2 with hε
  have hε0 : 0 < ε := by
    rw [hε]
    exact half_pos (lt_min hδ₁ hδ₂)
  have hε1 : ε < δ₁ := by
    rw [hε]
    have := min_le_left δ₁ δ₂
    linarith
  have hε2 : ε < δ₂ := by
    rw [hε]
    have := min_le_right δ₁ δ₂
    linarith
  -- strict increase
  have hincr : areaHθ θ ω Θ hP.nonempty h < areaHθ θ ω Θ hP.nonempty (pushH h t' ε) := by
    have hd : dist ε 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact hε1
    have hslopepos := hball hd (by simpa using hε0.ne')
    rw [slope_def_field, pushH_zero] at hslopepos
    have hdiv : 0 < (areaHθ θ ω Θ hP.nonempty (pushH h t' ε) - areaHθ θ ω Θ hP.nonempty h) / ε := by
      simpa [sub_zero, div_eq_inv_mul, mul_comm] using hslopepos
    have := (div_pos_iff.1 hdiv)
    rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
    · linarith
    · linarith
  -- contradiction with maximality
  obtain ⟨K₀, hK₀, hK₀area⟩ := hpoly ε ⟨hε0, hε2⟩
  have hmax := hK.2.2 K₀ hK₀
  rw [polyAreaθ_eq_areaHθ hP hK.1.1, ← hh] at hmax
  linarith

end Push

/-! ## Theorem 6.5.5: a balanced polygon cap contains its niche -/

section Contains

variable (hP : PolySetupθ θ ω Θ) {K : Set ℝ²}

variable (θ ω Θ) in
/-- The lower boundary of `F_ω ∖ N_Θ(h)`: the upper envelope of fan floor and niche roof. -/
def gfnθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) (x : ℝ) : ℝ := max (floorFθ θ ω h x) (roofRθ θ Θ hΘ h x)

omit hP in
lemma continuous_gfnθ (hΘ : Θ.Nonempty) (h : ℝ → ℝ) : Continuous (gfnθ θ ω Θ hΘ h) :=
  (continuous_floorFθ h).max (continuous_roofRθ hΘ h)

include hP in
lemma selection_gfnθ (h : ℝ → ℝ) (x : ℝ) :
    ∃ s ∈ diamondθFin θ ω Θ, x ∈ activeSet (gfnθ θ ω Θ hP.nonempty h) (famA1 h) famBs s := by
  rcases max_choice (floorFθ θ ω h x) (roofRθ θ Θ hP.nonempty h x) with hm | hm
  · obtain ⟨s, hs, he⟩ := floorF_memθ (θ := θ) (ω := ω) h x
    refine ⟨s, mem_diamondθFin_of_fan hs, ?_⟩
    show gfnθ θ ω Θ hP.nonempty h x = famA1 h s + famBs s * x
    rw [famA1_add, gfnθ, hm, he]
  · obtain ⟨r, hr, -, he⟩ := roofR_mem'θ hP h x
    refine ⟨r, hr, ?_⟩
    show gfnθ θ ω Θ hP.nonempty h x = famA1 h r + famBs r * x
    rw [famA1_add, gfnθ, hm, he]

include hP in
/-- The active sets of `g` inside `I` have measure `τ(s) sin s`. -/
theorem measureReal_activeSet_gfnθ (hK : IsPolyCapθ θ ω Θ K) {s : ℝ} (hs : s ∈ diamondθFin θ ω Θ) :
    volume.real (activeSet (gfnθ θ ω Θ hP.nonempty (supportFn K)) (famA1 (supportFn K)) famBs s ∩
        posUθ θ ω Θ (supportFn K)) =
      tauHθ θ ω Θ hP.nonempty (supportFn K) s * sin s := by
  set h := supportFn K with hh
  set g := gfnθ θ ω Θ hP.nonempty h with hg
  set A := activeSet g (famA1 h) famBs s with hA
  set T := tieAllθ θ ω Θ h with hT
  have hTnull : volume T = 0 := volume_tieAllθ hP h
  have hRU := posR_subset_posUθ hP hK
  -- the set identity off the tie set
  have hkey : (A ∩ posUθ θ ω Θ h) \ T =
      ((actRθ θ Θ hP.nonempty h s ∩ posRθ θ ω Θ hP.nonempty h) ∪
        ((actFθ θ ω h s ∩ posUθ θ ω Θ h) \ posRθ θ ω Θ hP.nonempty h)) \ T := by
    ext x
    constructor
    · rintro ⟨⟨hxA, hxU⟩, hxT⟩
      refine ⟨?_, hxT⟩
      by_cases hxR : x ∈ posRθ θ ω Θ hP.nonempty h
      · refine Or.inl ⟨?_, hxR⟩
        have hmax : g x = roofRθ θ Θ hP.nonempty h x := max_eq_right (le_of_lt hxR)
        show roofRθ θ Θ hP.nonempty h x = lineFn s (h s - 1) x
        rw [← hmax, ← famA1_add]
        exact hxA
      · refine Or.inr ⟨⟨?_, hxU⟩, hxR⟩
        have hlt : roofRθ θ Θ hP.nonempty h x < floorFθ θ ω h x := by
          rcases lt_or_gt_of_ne (roofR_ne_floorFθ hP hxT) with hlt | hlt
          · exact hlt
          · exact absurd hlt hxR
        have hmax : g x = floorFθ θ ω h x := max_eq_left hlt.le
        show floorFθ θ ω h x = lineFn s (h s - 1) x
        rw [← hmax, ← famA1_add]
        exact hxA
    · rintro ⟨hx, hxT⟩
      refine ⟨⟨?_, ?_⟩, hxT⟩
      · rcases hx with ⟨hxR, hxP⟩ | ⟨⟨hxF, hxU⟩, hxP⟩
        · have hmax : g x = roofRθ θ Θ hP.nonempty h x := max_eq_right (le_of_lt hxP)
          show g x = famA1 h s + famBs s * x
          rw [famA1_add, hmax]
          exact hxR
        · have hlt : roofRθ θ Θ hP.nonempty h x < floorFθ θ ω h x := by
            rcases lt_or_gt_of_ne (roofR_ne_floorFθ hP hxT) with hlt | hlt
            · exact hlt
            · exact absurd hlt hxP
          have hmax : g x = floorFθ θ ω h x := max_eq_left hlt.le
          show g x = famA1 h s + famBs s * x
          rw [famA1_add, hmax]
          exact hxF
      · rcases hx with ⟨-, hxP⟩ | ⟨⟨-, hxU⟩, -⟩
        · exact hRU hxP
        · exact hxU
  have hmeas := measure_eq_of_sdiff_eq hTnull hkey
  -- compute the measure of the right-hand side
  have hdisj : Disjoint (actRθ θ Θ hP.nonempty h s ∩ posRθ θ ω Θ hP.nonempty h)
      ((actFθ θ ω h s ∩ posUθ θ ω Θ h) \ posRθ θ ω Θ hP.nonempty h) :=
    Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2
  have hm1 : MeasurableSet ((actFθ θ ω h s ∩ posUθ θ ω Θ h) \ posRθ θ ω Θ hP.nonempty h) :=
    (((isClosed_actFθ (θ := θ) (ω := ω) h s).measurableSet).inter
      (measurableSet_posUθ h)).diff (measurableSet_posRθ hP h)
  have hfinU : volume (actFθ θ ω h s ∩ posUθ θ ω Θ h) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_posU_ne_topθ hP h) (measure_mono inter_subset_right)
  have hfinR : volume (actRθ θ Θ hP.nonempty h s ∩ posRθ θ ω Θ hP.nonempty h) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_posR_ne_topθ hP h) (measure_mono inter_subset_right)
  have hsub : actFθ θ ω h s ∩ posRθ θ ω Θ hP.nonempty h ⊆ actFθ θ ω h s ∩ posUθ θ ω Θ h :=
    inter_subset_inter_right _ hRU
  have hinter : (actFθ θ ω h s ∩ posUθ θ ω Θ h) ∩ posRθ θ ω Θ hP.nonempty h =
      actFθ θ ω h s ∩ posRθ θ ω Θ hP.nonempty h := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hRU hx.2⟩, hx.2⟩⟩
  have hsetdiff : (actFθ θ ω h s ∩ posUθ θ ω Θ h) \ posRθ θ ω Θ hP.nonempty h =
      (actFθ θ ω h s ∩ posUθ θ ω Θ h) \ (actFθ θ ω h s ∩ posRθ θ ω Θ hP.nonempty h) := by
    ext x
    constructor
    · rintro ⟨hx, hxR⟩
      exact ⟨hx, fun hc => hxR hc.2⟩
    · rintro ⟨hx, hxR⟩
      exact ⟨hx, fun hc => hxR ⟨hx.1, hc⟩⟩
  have hfinR' : volume (actFθ θ ω h s ∩ posRθ θ ω Θ hP.nonempty h) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_posR_ne_topθ hP h) (measure_mono inter_subset_right)
  have hdiff : volume ((actFθ θ ω h s ∩ posUθ θ ω Θ h) \ posRθ θ ω Θ hP.nonempty h) =
      volume (actFθ θ ω h s ∩ posUθ θ ω Θ h) - volume (actFθ θ ω h s ∩ posRθ θ ω Θ hP.nonempty h) := by
    rw [hsetdiff, measure_sdiff hsub (((isClosed_actFθ (θ := θ) (ω := ω) h s).measurableSet).inter
      (measurableSet_posRθ hP h)).nullMeasurableSet hfinR']
  have hfin2 : volume (actFθ θ ω h s ∩ posUθ θ ω Θ h) -
      volume (actFθ θ ω h s ∩ posRθ θ ω Θ hP.nonempty h) ≠ ⊤ := ne_top_of_le_ne_top hfinU tsub_le_self
  rw [measureReal_def, hmeas, measure_union hdisj hm1, hdiff, tauHθ,
    div_mul_cancel₀ _ (hP.sin_pos hs).ne', ENNReal.toReal_add hfinR hfin2,
    ENNReal.toReal_sub_of_le (measure_mono hsub) hfinU]
  simp only [measureReal_def]
  ring

include hP in
/-- The cap lies right of `V_L`. -/
lemma posU_subset_Ioiθ (hK : IsPolyCapθ θ ω Θ K) :
    posUθ θ ω Θ (supportFn K) ⊆ Ioi (cornerL θ ω K 0) := by
  have hmem : ∀ x ∈ posUθ θ ω Θ (supportFn K), cornerL θ ω K 0 ≤ x := by
    intro x hx
    have hx' : floorFθ θ ω (supportFn K) x < roofUθ θ ω Θ (supportFn K) x := hx
    set y := (floorFθ θ ω (supportFn K) x + roofUθ θ ω Θ (supportFn K) x) / 2 with hy
    have hp : pt x y ∈ capHθ θ ω Θ (supportFn K) := by
      constructor <;> simp only [pt_zero, pt_one, hy] <;> linarith
    rw [capH_supportFnθ hP hK] at hp
    have := hK.1.cornerL_le_coord hP.setup hp
    rwa [pt_zero] at this
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_posUθ (θ := θ) (ω := ω) (Θ := Θ)
    (supportFn K)) x hx
  have hmem' : x - δ / 2 ∈ posUθ θ ω Θ (supportFn K) := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, show x - δ / 2 - x = -(δ / 2) by ring, abs_neg,
      abs_of_pos (by linarith)]
    linarith
  have := hmem _ hmem'
  simp only [mem_Ioi]
  linarith

include hP in
/-- `I = (V_L, V_R)` (Theorem 6.4.1). -/
lemma posU_eq_Iooθ (hK : IsPolyCapθ θ ω Θ K) :
    posUθ θ ω Θ (supportFn K) = Ioo (cornerL θ ω K 0) (cornerR θ K 0) :=
  subset_antisymm (fun _ hx => ⟨posU_subset_Ioiθ hP hK hx, posU_subset_Iioθ hP hK hx⟩)
    (Ioo_subset_posUθ hP hK)

include hP in
lemma gfn_eq_roofU_rightθ (hK : IsPolyCapθ θ ω Θ K) :
    gfnθ θ ω Θ hP.nonempty (supportFn K) (cornerR θ K 0) =
      roofUθ θ ω Θ (supportFn K) (cornerR θ K 0) := by
  set h := supportFn K with hh
  set b := cornerR θ K 0 with hb
  have hA : cornerR θ K ∈ capHθ θ ω Θ h := by
    rw [capH_supportFnθ hP hK]
    exact hK.1.cornerR_mem hP.setup
  have hAy : cornerR θ K 1 = 0 := cornerR_one θ K
  have h1 : floorFθ θ ω h b ≤ roofUθ θ ω Θ h b := by
    have := hA.1
    have := hA.2
    rw [hAy] at *
    linarith
  have h2 : roofUθ θ ω Θ h b ≤ floorFθ θ ω h b := by
    by_contra hcon
    push Not at hcon
    have hmem : b ∈ posUθ θ ω Θ h := hcon
    have hlt := posU_subset_Iioθ hP hK hmem
    rw [mem_Iio] at hlt
    exact lt_irrefl _ hlt
  have h3 : roofRθ θ Θ hP.nonempty h b ≤ floorFθ θ ω h b := by
    by_contra hcon
    push Not at hcon
    have hmem : b ∈ posRθ θ ω Θ hP.nonempty h := hcon
    have hlt := posU_subset_Iioθ hP hK (posR_subset_posUθ hP hK hmem)
    rw [mem_Iio] at hlt
    exact lt_irrefl _ hlt
  rw [gfnθ, max_eq_left h3]
  linarith

/-- **Theorem 6.5.5** (Baek's Theorem 3.4.10), in graph form: a polygon cap with
`σ = τ` on `Θ⋄` contains its polygon niche. -/
theorem polyNiche_subset_of_balancedθ (hK : IsPolyCapθ θ ω Θ K)
    (hbal : ∀ s ∈ diamondθFin θ ω Θ,
      sigmaHθ θ ω Θ (supportFn K) s = tauHθ θ ω Θ hP.nonempty (supportFn K) s) :
    polyNicheθ θ ω Θ K ⊆ K := by
  set h := supportFn K with hh
  set b := cornerR θ K 0 with hb
  set g := gfnθ θ ω Θ hP.nonempty h with hg
  have hcontg : Continuous g := continuous_gfnθ hP.nonempty h
  have hselg := selection_gfnθ hP h
  have hselU := selection_roofUθ (θ := θ) (ω := ω) (Θ := Θ) h
  have hdist1 := affDistinct1θ hP h
  have hdist0 := affDistinct0θ hP h
  -- the key inequality `g ≤ U` on `I`
  have key : ∀ x ∈ posUθ θ ω Θ h, g x ≤ roofUθ θ ω Θ h x := by
    intro x hx
    rw [roofUθ, Finset.le_inf'_iff]
    intro s₀ hs₀
    -- an edge point of `K` for the angle `s₀`
    obtain ⟨q, hqK, hq⟩ := exists_supportFn_eq hK.1.isCompact hK.1.nonempty s₀
    set xs := q 0 with hxs
    have hxsb : xs ≤ b := hK.1.coord_le_cornerR hP.setup hqK
    have hqline : q 1 = lineFn s₀ (h s₀) xs := by
      have h1 : q 1 ≤ lineFn s₀ (h s₀) xs := by
        rw [← hh] at hq
        exact (le_lineFn_iff (hP.sin_pos hs₀) (h s₀) q).2 (le_of_eq hq)
      have h2 : lineFn s₀ (h s₀) xs ≤ q 1 := by
        rw [← hh] at hq
        exact (lineFn_le_iff (hP.sin_pos hs₀) (h s₀) q).2 (ge_of_eq hq)
      linarith
    have hUxs : roofUθ θ ω Θ h xs = lineFn s₀ (h s₀) xs := by
      refine le_antisymm (Finset.inf'_le _ hs₀) ?_
      have hqcap : q ∈ capHθ θ ω Θ h := by rw [capH_supportFnθ hP hK]; exact hqK
      rw [← hqline]
      exact hqcap.2
    have hxb : x < b := posU_subset_Iioθ hP hK hx
    -- FTC for `g` on `[x, b]` and for `U` on `[xs, b]`
    have hftcg := sub_eq_sum_mul_measureReal_activeSet hdist1 hcontg hselg hxb.le
    have hftcU := sub_eq_sum_mul_measureReal_activeSet hdist0
      (continuous_roofUθ (θ := θ) (ω := ω) (Θ := Θ) h) hselU hxsb
    have hpartg := sum_measureReal_activeSet_inter hdist1 hcontg hselg
      (measurableSet_Icc (a := x) (b := b)) measure_Icc_lt_top.ne
    have hpartU := sum_measureReal_activeSet_inter hdist0
      (continuous_roofUθ (θ := θ) (ω := ω) (Θ := Θ) h) hselU
      (measurableSet_Icc (a := xs) (b := b)) measure_Icc_lt_top.ne
    rw [Real.volume_real_Icc, max_eq_left (by linarith : (0:ℝ) ≤ b - x)] at hpartg
    rw [Real.volume_real_Icc, max_eq_left (by linarith : (0:ℝ) ≤ b - xs)] at hpartU
    -- termwise comparison of the two sums
    have hterm : ∀ s ∈ diamondθFin θ ω Θ,
        (famBs s - famBs s₀) *
            volume.real (activeSet (roofUθ θ ω Θ h) (famA0 h) famBs s ∩ Icc xs b) ≤
          (famBs s - famBs s₀) *
            volume.real (activeSet g (famA1 h) famBs s ∩ Icc x b) := by
      intro s hs
      rcases lt_trichotomy (famBs s) (famBs s₀) with hlt | heq | hgt
      · -- `s < s₀`: the whole `g`-piece fits into the `U`-piece
        have hsubU : actUθ θ ω Θ h s ∩ posUθ θ ω Θ h ⊆ Icc xs b := by
          rintro y ⟨hyU, hyP⟩
          refine ⟨?_, le_of_lt (posU_subset_Iioθ hP hK hyP)⟩
          have e1 : lineFn s (h s) y ≤ lineFn s₀ (h s₀) y := by
            have : roofUθ θ ω Θ h y = lineFn s (h s) y := hyU
            rw [← this, roofUθ]
            exact Finset.inf'_le _ hs₀
          have e2 : lineFn s₀ (h s₀) xs ≤ lineFn s (h s) xs := by
            rw [← hUxs, roofUθ]
            exact Finset.inf'_le _ hs
          rw [← famA0_add, ← famA0_add] at e1 e2
          nlinarith [e1, e2, hlt]
        have hsubg : activeSet g (famA1 h) famBs s ∩ Icc x b ⊆
            (activeSet g (famA1 h) famBs s ∩ posUθ θ ω Θ h) ∪ {b} := by
          rintro y ⟨hyg, hy1, hy2⟩
          rcases eq_or_lt_of_le hy2 with rfl | hy3
          · exact Or.inr rfl
          · refine Or.inl ⟨hyg, ?_⟩
            rw [posU_eq_Iooθ hP hK] at hx ⊢
            exact ⟨lt_of_lt_of_le hx.1 hy1, hy3⟩
        have hfin1 : volume (activeSet g (famA1 h) famBs s ∩ posUθ θ ω Θ h) ≠ ⊤ :=
          ne_top_of_le_ne_top (volume_posU_ne_topθ hP h) (measure_mono inter_subset_right)
        have hcg : volume.real (activeSet g (famA1 h) famBs s ∩ Icc x b) ≤
            volume.real (activeSet g (famA1 h) famBs s ∩ posUθ θ ω Θ h) := by
          have hle : volume (activeSet g (famA1 h) famBs s ∩ Icc x b) ≤
              volume (activeSet g (famA1 h) famBs s ∩ posUθ θ ω Θ h) := by
            calc volume (activeSet g (famA1 h) famBs s ∩ Icc x b)
                ≤ volume ((activeSet g (famA1 h) famBs s ∩ posUθ θ ω Θ h) ∪ {b}) :=
                  measure_mono hsubg
              _ ≤ volume (activeSet g (famA1 h) famBs s ∩ posUθ θ ω Θ h) +
                    volume ({b} : Set ℝ) := measure_union_le (μ := volume) _ _
              _ = volume (activeSet g (famA1 h) famBs s ∩ posUθ θ ω Θ h) := by
                  rw [Real.volume_singleton, add_zero]
          exact ENNReal.toReal_mono hfin1 hle
        have hcU : volume.real (actUθ θ ω Θ h s ∩ posUθ θ ω Θ h) ≤
            volume.real (activeSet (roofUθ θ ω Θ h) (famA0 h) famBs s ∩ Icc xs b) := by
          rw [← actU_eqθ]
          refine measureReal_mono (subset_inter inter_subset_left hsubU) ?_
          exact ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right)
        have hkey : volume.real (activeSet g (famA1 h) famBs s ∩ Icc x b) ≤
            volume.real (activeSet (roofUθ θ ω Θ h) (famA0 h) famBs s ∩ Icc xs b) := by
          refine le_trans hcg (le_trans (le_of_eq ?_) hcU)
          rw [measureReal_activeSet_gfnθ hP hK hs, ← hbal s hs, sigmaHθ,
            div_mul_cancel₀ _ (hP.sin_pos hs).ne']
        nlinarith [hkey, hlt]
      · -- `s = s₀`
        rw [heq]
        simp
      · -- `s > s₀`: the `U`-piece is a single point
        have hzero : volume.real (activeSet (roofUθ θ ω Θ h) (famA0 h) famBs s ∩ Icc xs b) = 0 := by
          have hsub : activeSet (roofUθ θ ω Θ h) (famA0 h) famBs s ∩ Icc xs b ⊆ {xs} := by
            rintro y ⟨hyU, hy1, -⟩
            have hyU' : roofUθ θ ω Θ h y = lineFn s (h s) y := by
              have hy' : y ∈ actUθ θ ω Θ h s := by rw [actU_eqθ]; exact hyU
              exact hy'
            have e1 : lineFn s (h s) y ≤ lineFn s₀ (h s₀) y := by
              rw [← hyU', roofUθ]
              exact Finset.inf'_le _ hs₀
            have e2 : lineFn s₀ (h s₀) xs ≤ lineFn s (h s) xs := by
              rw [← hUxs, roofUθ]
              exact Finset.inf'_le _ hs
            rw [← famA0_add, ← famA0_add] at e1 e2
            have : y ≤ xs := by nlinarith [e1, e2, hgt]
            exact le_antisymm this hy1
          have hmono : volume (activeSet (roofUθ θ ω Θ h) (famA0 h) famBs s ∩ Icc xs b) ≤
              volume ({xs} : Set ℝ) := measure_mono hsub
          rw [Real.volume_singleton] at hmono
          simp only [measureReal_def]
          exact (ENNReal.toReal_eq_zero_iff _).2 (Or.inl (le_antisymm hmono bot_le))
        rw [hzero, mul_zero]
        exact mul_nonneg (by linarith) measureReal_nonneg
    have hsum := Finset.sum_le_sum hterm
    have hexp : ∀ c : ℝ → ℝ, ∑ s ∈ diamondθFin θ ω Θ, (famBs s - famBs s₀) * c s
        = (∑ s ∈ diamondθFin θ ω Θ, famBs s * c s) - famBs s₀ * ∑ s ∈ diamondθFin θ ω Θ, c s := by
      intro c
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hgb : g b = roofUθ θ ω Θ h b := gfn_eq_roofU_rightθ hP hK
    rw [hexp, hexp, ← hftcg, ← hftcU, hpartg, hpartU, hUxs, ← famA0_add, hgb] at hsum
    rw [← famA0_add]
    linarith
  -- conclude
  intro p hp
  rw [polyNicheθ_eq_nicheHθ hP hK.1] at hp
  obtain ⟨hlow, hlt⟩ := hp
  have hxR : p 0 ∈ posRθ θ ω Θ hP.nonempty h := lt_of_le_of_lt hlow hlt
  have hxU := posR_subset_posUθ hP hK hxR
  have hkey := key (p 0) hxU
  rw [← capH_supportFnθ hP hK]
  refine ⟨hlow, ?_⟩
  have : roofRθ θ Θ hP.nonempty h (p 0) ≤ g (p 0) := le_max_right _ _
  linarith

end Contains

end AngledSofa.Acute
