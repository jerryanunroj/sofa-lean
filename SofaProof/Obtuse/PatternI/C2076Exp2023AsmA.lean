import SofaProof.Obtuse.PatternI.C2076Exp2023Asm

/-!
# Theorem 20.2.3(b): the law on the `α`-sides

Fix `0 ≤ a ≤ b < θ` and a small margin `η`. The exposed length of `K` over `α([a, b])` is at
most the `liminf` of the polygon exposed lengths over the open arc `α((a - η, b + η))`
(Lemma 20.2.2). That arc is carried by the nodes of `Θ_{n_i}` in `(a - η, b + η)`. Spreading
the mass of node `j` over the cell `[jδ_i, (j + 1)δ_i)`, the abstract limit step bounds the
`liminf` by `∫ ρ_α`: the cells are dominated by the uniform bound, and the pointwise limit is
`C2076Exp2023SeqPt.lean`. The margin then goes to zero.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.E2023

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²} {k : ℕ → ℕ} {Ks : ℕ → Set ℝ²} {εs : ℕ → ℝ}

/-- Two cells `[jδ, (j + 1)δ)` and `[j'δ, (j' + 1)δ)` sharing a point are equal. -/
theorem eq_of_cells {δ z : ℝ} (hδ : 0 < δ) {j j' : ℕ} (h1 : (j : ℝ) * δ ≤ z)
    (h2 : z < j' * δ + δ) (h3 : (j' : ℝ) * δ ≤ z) (h4 : z < j * δ + δ) : j = j' := by
  have a1 : (j : ℝ) < j' + 1 := lt_of_mul_lt_mul_right (by linarith) hδ.le
  have a2 : (j' : ℝ) < j + 1 := lt_of_mul_lt_mul_right (by linarith) hδ.le
  have b1 : j < j' + 1 := by exact_mod_cast a1
  have b2 : j' < j + 1 := by exact_mod_cast a2
  omega

/-- The nodes of `Θ_{n_i}` in `(x, y)`. -/
def SA (θ : ℝ) (k : ℕ → ℕ) (x y : ℝ) (i : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 (2 ^ (k i + 2))).filter (fun j => node θ (2 ^ (k i + 2)) j ∈ Ioo x y)

/-- The `α`-cell `[t_j, t_j + δ_i)`. -/
def cA (θ : ℝ) (k : ℕ → ℕ) (i j : ℕ) : Set ℝ :=
  Ico (node θ (2 ^ (k i + 2)) j) (node θ (2 ^ (k i + 2)) j + dl θ k i)

theorem mem_SA {x y : ℝ} {i j : ℕ} : j ∈ SA θ k x y i ↔
    (0 < j ∧ j < 2 ^ (k i + 2)) ∧ node θ (2 ^ (k i + 2)) j ∈ Ioo x y := by
  unfold SA; rw [Finset.mem_filter, Finset.mem_Ioo]

theorem node_dl (θ : ℝ) (k : ℕ → ℕ) (i j : ℕ) :
    node θ (2 ^ (k i + 2)) j = j * dl θ k i := node_pow_eq θ _ j

theorem disj_cA {θ : ℝ} (hθ : 0 < θ) (i : ℕ) (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (cA θ k i) := by
  intro j _ j' _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz hz'
  have hδ : 0 < dl θ k i := div_pos hθ (by positivity)
  unfold cA at hz hz'
  rw [node_dl] at hz hz'
  exact hne (eq_of_cells hδ hz.1 hz'.2 hz'.1 hz.2)

namespace SeqData

variable (hS : SeqData θ K k Ks εs) (hL : Lem2021) (hL2 : Lem2022)
include hS hL

/-- The cell bound at a point of `(x, y) ∩ (0, θ)` where the faces of `K` are degenerate. -/
theorem cellA_le {M : ℝ} (hM0 : 0 ≤ M)
    (hunif : ∀ᶠ i in atTop, ∀ j, 0 < j → j + 1 < 2 ^ (k i + 2) →
      mA θ k Ks i j ≤ ENNReal.ofReal (M * dl θ k i))
    {x y z : ℝ} (hz0 : 0 < z) (hzθ : z < θ) (hdA : edgeLength K (al θ z) = 0)
    (hdB : edgeLength K (be z) = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, cellF (dl θ k) (SA θ k x y) (cA θ k) (mA θ k Ks) i z ≤
      ENNReal.ofReal (rhoA θ K M z) + ENNReal.ofReal η := by
  filter_upwards [hS.ptA hL hz0 hzθ hdA hdB hη, hunif, hS.eventually_jA hz0 hzθ]
    with i hp hu hj
  refine cellF_le (disj_cA hS.θpos i _) fun j _ hzc => ?_
  have hδ := hS.dl_pos i
  have hjj : j = jA θ k z i := by
    unfold cA at hzc; rw [node_dl] at hzc
    unfold jA
    rw [eq_comm, Nat.floor_eq_iff (div_nonneg hz0.le hδ.le), le_div_iff₀ hδ, div_lt_iff₀ hδ]
    exact ⟨hzc.1, by linarith [hzc.2]⟩
  subst hjj
  have hb := le_min_bound hδ hη (hu _ (by omega) hj.2) hp
  have e : sFr θ K z = sFl θ K z := by
    have := sFr_sub_sFl θ K z; rw [hdA] at this; linarith
  have hr : rhoA θ K M z = min M (lawRaw (sGr θ K z / sin θ) (sFl θ K z / sin θ)
      (cornerH θ K z)) := by
    rw [rhoA, e, armG_eq_sGr]
  rw [hr]
  exact div_le_of_le_ofReal (le_min hM0 (lawRaw_nonneg _ _ _)) hη hb

include hL2 in
/-- **The interval bound on the `α`-sides.** -/
theorem alpha_bound (hint : (interior K).Nonempty) {M : ℝ} (hM0 : 0 ≤ M)
    (hunif : ∀ᶠ i in atTop, ∀ j, 0 < j → j + 1 < 2 ^ (k i + 2) →
      mA θ k Ks i j ≤ ENNReal.ofReal (M * dl θ k i))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < θ) :
    expLen θ K (al θ '' Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, rhoA θ K M t) := by
  have hKc := hS.cap.isCompact
  have hKne := hS.cap.nonempty
  have hρm := measurable_rhoA (θ := θ) hKc hKne M
  refine le_of_margin hρm (rhoA_nonneg hM0) (rhoA_le M) (lt_min (sub_pos.2 hb)
    (sub_pos.2 hS.hπ)) fun η hη hηlt => ?_
  have hη1 : η < θ - b := hηlt.trans_le (min_le_left _ _)
  have hη2 : η < π - θ := hηlt.trans_le (min_le_right _ _)
  set x := a - η
  set y := b + η
  have hxy : x ≤ y := by linarith
  have hyθ : y < θ := by linarith
  -- Lemma 20.2.2 on the open arc.
  have hopen : IsOpen (al θ '' Ioo x y) := by rw [al_image_Ioo]; exact isOpen_Ioo
  have h1 : expLen θ K (al θ '' Icc a b) ≤ expLen θ K (al θ '' Ioo x y) :=
    expLen_mono (image_mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h2 := hL2 θ hS.h0 hS.h1 k Ks K hS.poly hS.cap hint hS.lim _ hopen
  -- The polygon arcs are carried by the nodes.
  have h3 : liminf (fun i => expLenN θ (2 ^ (k i + 2)) (Ks i) (al θ '' Ioo x y)) atTop ≤
      liminf (fun i => ∑ j ∈ SA θ k x y i, mA θ k Ks i j) atTop := by
    refine liminf_le_liminf (Eventually.of_forall fun i => ?_)
    have hn2 : 1 < 2 ^ (k i + 2) := by have := four_le (k := k) i; omega
    exact expLenN_al_Ioo_le hS.θpos hS.hπ hn2 (hS.poly i) (hS.intN i) (by linarith) hyθ.le
  -- The abstract limit step.
  have h4 : liminf (fun i => ∑ j ∈ SA θ k x y i, mA θ k Ks i j) atTop ≤
      ENNReal.ofReal (∫ t in x..y, rhoA θ K M t) := by
    refine liminf_sum_le (S := SA θ k x y) (c := cA θ k) (m := mA θ k Ks)
      (x' := x - 1) (y' := y + 1) hS.dl_pos
      (fun i j => measurableSet_Ico) (fun i j => by unfold cA; rw [Real.volume_Ico, add_sub_cancel_left])
      (fun i => disj_cA hS.θpos i _) hρm (rhoA_nonneg hM0) (rhoA_le M) hxy ?_ ?_
    · filter_upwards [hunif, hS.tendsto_dl'.eventually (gt_mem_nhds (sub_pos.2 hyθ)),
        hS.tendsto_dl'.eventually (gt_mem_nhds one_pos)] with i hu hd1 hd2 j hj
      rw [mem_SA] at hj
      obtain ⟨⟨hj0, _⟩, hjx, hjy⟩ := hj
      have hj1 : j + 1 < 2 ^ (k i + 2) := by
        refine lt_pow_of ?_ (hS.dl_pos i)
        rw [node_dl] at hjy; push_cast; linarith
      refine ⟨hu j hj0 hj1, fun z hz => ?_⟩
      unfold cA at hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · have hny : ∀ᵐ z : ℝ, z ≠ y := by rw [ae_iff]; simp
      filter_upwards [SideLimit.ae_edgeLength_al_eq_zero hKc hKne θ, SideLimit.ae_edgeLength_be_eq_zero hKc hKne,
        hny] with z hdA hdB hzy η' hη'
      by_cases hz : z ∈ Ioo x y ∧ 0 < z ∧ z < θ
      · rw [indicator_of_mem hz.1]
        exact hS.cellA_le hL hM0 hunif hz.2.1 hz.2.2 hdA hdB hη'
      -- Off `(x, y) ∩ (0, θ)` the cells eventually miss `z`.
      have hno : ∀ᶠ i in atTop, ∀ j ∈ SA θ k x y i, z ∉ cA θ k i j := by
        rcases lt_or_gt_of_ne hzy with hlt | hgt
        · refine Eventually.of_forall fun i j hj hzc => hz ?_
          rw [mem_SA] at hj
          obtain ⟨⟨hj0, hjn⟩, hjx, _⟩ := hj
          unfold cA at hzc
          rw [node_dl] at hzc hjx
          have hδ := hS.dl_pos i
          have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
          have hjn' : (j : ℝ) + 1 ≤ ((2 ^ (k i + 2) : ℕ) : ℝ) := by exact_mod_cast hjn
          have hθ' := cast_pow_mul_dl (θ := θ) (k := k) i
          refine ⟨⟨by linarith [hzc.1], hlt⟩, by nlinarith [hzc.1], ?_⟩
          nlinarith [hzc.2]
        · filter_upwards [hS.tendsto_dl'.eventually (gt_mem_nhds (sub_pos.2 hgt))] with
            i hi j hj hzc
          rw [mem_SA] at hj
          unfold cA at hzc
          linarith [hj.2.2, hzc.2]
      filter_upwards [hno] with i hi
      exact (cellF_le (disj_cA hS.θpos i _) fun j hj hzc => absurd hzc (hi j hj)).trans
        zero_le
  exact h1.trans (h2.trans (h3.trans h4))

end SeqData

end AngledSofa.Obtuse.PatternI.C2076.E2023
