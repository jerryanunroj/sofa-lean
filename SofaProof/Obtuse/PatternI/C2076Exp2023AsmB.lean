import SofaProof.Obtuse.PatternI.C2076Exp2023AsmA

/-!
# Theorem 20.2.3(b): the law on the `β`-sides

This is the mirror of `C2076Exp2023AsmA.lean`, for `0 < a ≤ b ≤ θ`. The mass of node `j` is
spread over the cell `(t_j - δ_i, t_j]` to its left. The node next to `z` is then
`⌈z/δ_i⌉ δ_i`. The end node that has only one neighbor is the last one, which step E4
controls.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.E2023

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²} {k : ℕ → ℕ} {Ks : ℕ → Set ℝ²} {εs : ℕ → ℝ}

/-- The `β`-cell `(t_j - δ_i, t_j]`. -/
def cB (θ : ℝ) (k : ℕ → ℕ) (i j : ℕ) : Set ℝ :=
  Ioc (node θ (2 ^ (k i + 2)) j - dl θ k i) (node θ (2 ^ (k i + 2)) j)

theorem disj_cB {θ : ℝ} (hθ : 0 < θ) (i : ℕ) (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (cB θ k i) := by
  intro j _ j' _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz hz'
  have hδ : 0 < dl θ k i := div_pos hθ (by positivity)
  unfold cB at hz hz'
  rw [node_dl] at hz hz'
  -- Shift by `δ` to reuse the half-open comparison.
  have a1 : (j : ℝ) < j' + 1 := lt_of_mul_lt_mul_right (by nlinarith [hz.1, hz'.2]) hδ.le
  have a2 : (j' : ℝ) < j + 1 := lt_of_mul_lt_mul_right (by nlinarith [hz'.1, hz.2]) hδ.le
  have b1 : j < j' + 1 := by exact_mod_cast a1
  have b2 : j' < j + 1 := by exact_mod_cast a2
  exact hne (by omega)

namespace SeqData

variable (hS : SeqData θ K k Ks εs) (hL : Lem2021) (hL2 : Lem2022)
include hS hL

/-- The cell bound at a point of `(x, y) ∩ (0, θ)` where the faces of `K` are degenerate. -/
theorem cellB_le {M : ℝ} (hM0 : 0 ≤ M)
    (hunif : ∀ᶠ i in atTop, ∀ j, 1 < j → j < 2 ^ (k i + 2) →
      mB θ k Ks i j ≤ ENNReal.ofReal (M * dl θ k i))
    {x y z : ℝ} (hz0 : 0 < z) (hzθ : z < θ) (hdA : edgeLength K (al θ z) = 0)
    (hdB : edgeLength K (be z) = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, cellF (dl θ k) (SA θ k x y) (cB θ k) (mB θ k Ks) i z ≤
      ENNReal.ofReal (rhoB θ K M z) + ENNReal.ofReal η := by
  filter_upwards [hS.ptB hL hz0 hzθ hdA hdB hη, hunif, hS.eventually_jB hz0 hzθ]
    with i hp hu hj
  refine cellF_le (disj_cB hS.θpos i _) fun j hjS hzc => ?_
  have hδ := hS.dl_pos i
  rw [mem_SA] at hjS
  have hjj : j = jB θ k z i := by
    unfold cB at hzc; rw [node_dl] at hzc
    unfold jB
    rw [eq_comm, Nat.ceil_eq_iff (by omega), Nat.cast_sub (by omega), lt_div_iff₀ hδ,
      div_le_iff₀ hδ]
    push_cast
    exact ⟨by linarith [hzc.1], hzc.2⟩
  subst hjj
  have hb := le_min_bound hδ hη (hu _ (by omega) (by omega)) hp
  have e : sFr θ K z = sFl θ K z := by
    have := sFr_sub_sFl θ K z; rw [hdA] at this; linarith
  have hr : rhoB θ K M z = min M (lawRaw (sFl θ K z / sin θ) (sGr θ K z / sin θ)
      (cornerH θ K z)) := by
    rw [rhoB, e, armG_eq_sGr]
  rw [hr]
  exact div_le_of_le_ofReal (le_min hM0 (lawRaw_nonneg _ _ _)) hη hb

include hL2 in
/-- **The interval bound on the `β`-sides.** -/
theorem beta_bound (hint : (interior K).Nonempty) {M : ℝ} (hM0 : 0 ≤ M)
    (hunif : ∀ᶠ i in atTop, ∀ j, 1 < j → j < 2 ^ (k i + 2) →
      mB θ k Ks i j ≤ ENNReal.ofReal (M * dl θ k i))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ θ) :
    expLen θ K (be '' Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, rhoB θ K M t) := by
  have hKc := hS.cap.isCompact
  have hKne := hS.cap.nonempty
  have hρm := measurable_rhoB (θ := θ) hKc hKne M
  refine le_of_margin hρm (rhoB_nonneg hM0) (rhoB_le M) (lt_min ha
    (sub_pos.2 hS.hπ)) fun η hη hηlt => ?_
  have hη1 : η < a := hηlt.trans_le (min_le_left _ _)
  have hη2 : η < π - θ := hηlt.trans_le (min_le_right _ _)
  set x := a - η
  set y := b + η
  have hxy : x ≤ y := by linarith
  have hx0 : 0 < x := by linarith
  have hyπ : y < π := by linarith
  have hopen : IsOpen (be '' Ioo x y) := by rw [be_image_Ioo]; exact isOpen_Ioo
  have h1 : expLen θ K (be '' Icc a b) ≤ expLen θ K (be '' Ioo x y) :=
    expLen_mono (image_mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h2 := hL2 θ hS.h0 hS.h1 k Ks K hS.poly hS.cap hint hS.lim _ hopen
  have h3 : liminf (fun i => expLenN θ (2 ^ (k i + 2)) (Ks i) (be '' Ioo x y)) atTop ≤
      liminf (fun i => ∑ j ∈ SA θ k x y i, mB θ k Ks i j) atTop := by
    refine liminf_le_liminf (Eventually.of_forall fun i => ?_)
    have hn2 : 1 < 2 ^ (k i + 2) := by have := four_le (k := k) i; omega
    exact expLenN_be_Ioo_le hS.θpos hS.hπ hn2 (hS.poly i) (hS.intN i) hx0.le hyπ
  have h4 : liminf (fun i => ∑ j ∈ SA θ k x y i, mB θ k Ks i j) atTop ≤
      ENNReal.ofReal (∫ t in x..y, rhoB θ K M t) := by
    refine liminf_sum_le (S := SA θ k x y) (c := cB θ k) (m := mB θ k Ks)
      (x' := x - 1) (y' := y + 1) hS.dl_pos
      (fun i j => measurableSet_Ioc)
      (fun i j => by unfold cB; rw [Real.volume_Ioc, sub_sub_cancel])
      (fun i => disj_cB hS.θpos i _) hρm (rhoB_nonneg hM0) (rhoB_le M) hxy ?_ ?_
    · filter_upwards [hunif, hS.tendsto_dl'.eventually (gt_mem_nhds hx0),
        hS.tendsto_dl'.eventually (gt_mem_nhds one_pos)] with i hu hd1 hd2 j hj
      rw [mem_SA] at hj
      obtain ⟨⟨hj0, hjn⟩, hjx, hjy⟩ := hj
      have hj1 : 1 < j := by
        by_contra hc
        have : j = 1 := by omega
        subst this
        rw [node_dl] at hjx
        push_cast at hjx
        linarith
      refine ⟨hu j hj1 hjn, fun z hz => ?_⟩
      unfold cB at hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · have hnx : ∀ᵐ z : ℝ, z ≠ x := by rw [ae_iff]; simp
      filter_upwards [SideLimit.ae_edgeLength_al_eq_zero hKc hKne θ,
        SideLimit.ae_edgeLength_be_eq_zero hKc hKne, hnx] with z hdA hdB hzx η' hη'
      by_cases hz : z ∈ Ioo x y ∧ 0 < z ∧ z < θ
      · rw [indicator_of_mem hz.1]
        exact hS.cellB_le hL hM0 hunif hz.2.1 hz.2.2 hdA hdB hη'
      have hno : ∀ᶠ i in atTop, ∀ j ∈ SA θ k x y i, z ∉ cB θ k i j := by
        rcases lt_or_gt_of_ne hzx with hlt | hgt
        · filter_upwards [hS.tendsto_dl'.eventually (gt_mem_nhds (sub_pos.2 hlt))] with
            i hi j hj hzc
          rw [mem_SA] at hj
          unfold cB at hzc
          linarith [hj.2.1, hzc.1]
        · refine Eventually.of_forall fun i j hj hzc => hz ?_
          rw [mem_SA] at hj
          obtain ⟨⟨hj0, hjn⟩, hjx, hjy⟩ := hj
          unfold cB at hzc
          rw [node_dl] at hzc hjy
          have hjn' : (j : ℝ) + 1 ≤ ((2 ^ (k i + 2) : ℕ) : ℝ) := by exact_mod_cast hjn
          have hθ' := cast_pow_mul_dl (θ := θ) (k := k) i
          have hδ := hS.dl_pos i
          refine ⟨⟨hgt, by linarith [hzc.2]⟩, by linarith, ?_⟩
          nlinarith [hzc.2]
      filter_upwards [hno] with i hi
      exact (cellF_le (disj_cB hS.θpos i _) fun j hj hzc => absurd hzc (hi j hj)).trans
        zero_le
  exact h1.trans (h2.trans (h3.trans h4))

end SeqData

end AngledSofa.Obtuse.PatternI.C2076.E2023
