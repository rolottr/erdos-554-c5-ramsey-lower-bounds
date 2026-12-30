/-
Portions adapted under the MIT license from Five.lean, solved-conjectures
45e4283b5ab171501afb5522aa05b78e760b4d80. Copyright (c) 2026 Repository contributors.
See LICENSE.external. Written project by Cinna Davis and OpenAI Codex,
Lean formalization by Farzan Ahmed Hossain with Claude Code, following ACJMR26.
We reuse the palette deletion, shell independence, triangle estimate and Ramsey
interface. The transposed sum below replaces the ordering and ball argument.
-/
import Conjectures.Erdos554OddCycleRatios.Five

namespace Pentagon
open Finset Erdos554OddCycleRatios

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

open Classical in
/-- Use the full neighbour mass in the first deletion, and reverse the
two-step walk before applying the second deletion. -/
lemma transpose_bound {G : SimpleGraph V} (h5 : NoC5 G) (μ ν : V → ℝ) (hμ : ∀ v, 0 ≤ μ v)
    (hν : ∀ v, 0 < ν v) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ : ∀ v, ν v ≤ τ)
    (H1 : ∀ S : Finset V, (∀ x ∈ S, ∃ y, G.Adj x y) → (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
      ∑ x ∈ S, ν x ≤ ∑ x with (x ∈ S ∨ ∃ y ∈ S, G.Adj y x), μ x)
    (m : ℝ) (hm : m = ∑ x with (∃ y, G.Adj x y), μ x) :
    (∑ x, ∑ y, if G.Adj x y then ν x * (ν y - μ y) else 0) ≤
      m ^ 2 + 8 * √(2 * τ * (∑ x, ν x) ^ 3) := by
  set A : Finset V := {x | ∃ y, G.Adj x y} with hA
  have memA : ∀ x, x ∈ A ↔ ∃ y, G.Adj x y := by intro x; simp [hA]
  have H1m : ∀ S : Finset V, (∀ x ∈ S, ∃ y, G.Adj x y) → (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
      ∑ x ∈ S, ν x ≤ m := by
    intro S hS hS'
    rw [hm]
    refine (H1 S hS hS').trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hμ _)
    intro x hx
    rw [memA]
    simp only [mem_filter, mem_univ, true_and] at hx
    rcases hx with h | ⟨y, _, h⟩
    · exact hS x h
    · exact ⟨y, h.symm⟩
  let S : V → Finset V := fun x => {y | G.Adj x y ∧ ¬ InTri G x y}
  let T : V → Finset V := fun x => {y | ∃ z, G.Adj x z ∧ G.Adj z y ∧ ¬ InTri G z y}
  have memS : ∀ x y, y ∈ S x ↔ G.Adj x y ∧ ¬ InTri G x y := by intro x y; simp [S]
  have memT : ∀ x y, y ∈ T x ↔ ∃ z, G.Adj x z ∧ G.Adj z y ∧ ¬ InTri G z y := by
    intro x y; simp [T]
  have noNT : ∀ x a, a ∈ T x → ¬ G.Adj x a := by
    intro x a ha hxa
    obtain ⟨z, h1, h2, h3⟩ := (memT x a).mp ha
    exact h3 ⟨x, h1.symm, hxa⟩
  have hSind : ∀ x, ∀ a ∈ S x, ∀ b ∈ S x, ¬ G.Adj a b := by
    intro x a ha b hb hab
    exact ((memS x a).mp ha).2 ⟨b, ((memS x b).mp hb).1, hab.symm⟩
  have hTind : ∀ x, ∀ a ∈ T x, ∀ b ∈ T x, ¬ G.Adj a b := by
    intro x a ha b hb hab
    have na := noNT x a ha
    have nb := noNT x b hb
    obtain ⟨z, h1, h2, h3⟩ := (memT x a).mp ha
    obtain ⟨w, k1, k2, k3⟩ := (memT x b).mp hb
    by_cases hzw : z = w
    · subst hzw
      exact h3 ⟨b, k2, hab.symm⟩
    · refine h5 x z a b w ?_ ?_ ?_ hzw ?_ h1 h2 hab k2.symm k1.symm
      · rintro rfl; exact nb hab
      · rintro rfl; exact na hab.symm
      · rintro rfl; exact nb h1
      · rintro rfl; exact na k1
  have hTv : ∀ x, ∑ y ∈ T x, ν y ≤ m := by
    intro x
    apply H1m _ _ (hTind x)
    intro y hy
    obtain ⟨z, h1, h2, h3⟩ := (memT x y).mp hy
    exact ⟨z, h2.symm⟩
  have first : ∀ x, ∑ y ∈ S x, (ν y - μ y) ≤ ∑ z ∈ A, if x ∈ T z then μ z else 0 := by
    intro x
    have h := H1 (S x) (fun y hy => ⟨x, ((memS x y).mp hy).1.symm⟩) (hSind x)
    have decomp : ({z | z ∈ S x ∨ ∃ y ∈ S x, G.Adj y z} : Finset V) =
        S x ∪ A.filter (fun z => x ∈ T z) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_union, memA]
      refine or_congr_right ?_
      constructor
      · rintro ⟨y, hy, hyz⟩
        obtain ⟨hxy, hclean⟩ := (memS x y).mp hy
        refine ⟨⟨y, hyz.symm⟩, (memT z x).mpr ⟨y, hyz.symm, hxy.symm, ?_⟩⟩
        rintro ⟨a, ha, hb⟩
        exact hclean ⟨a, hb.symm, ha.symm⟩
      · rintro ⟨_, hx⟩
        obtain ⟨y, hzy, hyx, hclean⟩ := (memT z x).mp hx
        refine ⟨y, (memS x y).mpr ⟨hyx.symm, ?_⟩, hzy.symm⟩
        rintro ⟨a, ha, hb⟩
        exact hclean ⟨a, hb.symm, ha.symm⟩
    have dis : Disjoint (S x) (A.filter (fun z => x ∈ T z)) := by
      rw [Finset.disjoint_left]
      exact fun z hz hz' => noNT z x (mem_filter.mp hz').2 ((memS x z).mp hz).1.symm
    rw [decomp, Finset.sum_union dis] at h
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
    linarith
  have clean : (∑ x, ν x * ∑ y ∈ S x, (ν y - μ y)) ≤ m ^ 2 := by
    refine (sum_le_sum (s := univ) (fun x _ => mul_le_mul_of_nonneg_left (first x) (hν x).le)).trans ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, sq]
    calc
      _ ≤ ∑ z ∈ A, m * μ z := by
        apply sum_le_sum
        intro z _
        simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul]
        simpa using mul_le_mul_of_nonneg_right (hTv z) (hμ z)
      _ = m * m := by rw [← Finset.mul_sum]; exact congrArg (m * ·) hm.symm
  refine le_trans ?_ (add_le_add clean (triangle_edges_weight h5 ν hν τ hτ0 hτ))
  rw [← Finset.sum_add_distrib]
  apply sum_le_sum
  intro x _
  dsimp only [S]
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases he : G.Adj x y
  · by_cases ht : InTri G x y
    · simp [he, ht]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (hμ y)) (hν x).le
    · simp [he, ht]
  · simp [he]

noncomputable def factor (j : ℕ) : ℝ := √((j : ℝ) + 1) + 1 / 2
noncomputable def cost (d : ℕ) : ℝ := ∏ j ∈ Finset.Icc 1 d, factor j

lemma factor_pos (j : ℕ) : 0 < factor j := by unfold factor; positivity

lemma one_le_factor (j : ℕ) : 1 ≤ factor j := by
  have h : 1 ≤ √((j : ℝ) + 1) := Real.one_le_sqrt.mpr (by simp)
  unfold factor
  linarith

lemma cost_succ (d : ℕ) : cost (d + 1) = cost d * factor (d + 1) := by
  unfold cost
  rw [Finset.prod_Icc_succ_top (by omega)]

lemma cost_pos (d : ℕ) : 0 < cost d := by
  unfold cost; exact Finset.prod_pos fun _ _ => factor_pos _

lemma cost_mono : Monotone cost := by
  apply monotone_nat_of_le_succ
  intro d
  rw [cost_succ]
  exact le_mul_of_one_le_right (cost_pos d).le (one_le_factor _)

lemma one_le_cost (d : ℕ) : 1 ≤ cost d := by
  have := cost_mono (Nat.zero_le d)
  simpa [cost] using this


open Classical in
omit [DecidableEq V] in
lemma palette (P : V → Finset (Fin k)) (μ : V → ℝ) (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) :
    (∑ c, (∑ x with c ∈ P x, μ x) ^ 2) + 1 ≤
    (∑ x, √((#(P x) : ℝ) + 1) * μ x) ^ 2 := by
  set m : Fin k → ℝ := fun c => ∑ x with c ∈ P x, μ x with hm
  set Q := ∑ x, √((#(P x) : ℝ) + 1) * μ x with hQ
  have hr : ∀ x y, (#(P x ∩ P y) : ℝ) + 1 ≤ √((#(P x) : ℝ) + 1) * √((#(P y) : ℝ) + 1) := by
    intro x y
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    have h1 : (#(P x ∩ P y) : ℝ) ≤ #(P x) := by exact_mod_cast card_le_card inter_subset_left
    have h2 : (#(P x ∩ P y) : ℝ) ≤ #(P y) := by exact_mod_cast card_le_card inter_subset_right
    gcongr
  have e1 : ∑ c, m c ^ 2 = ∑ y, μ y * ∑ x, μ x * #(P x ∩ P y) := by
    have : ∀ c, m c ^ 2 = ∑ y, ∑ x, if c ∈ P x ∩ P y then μ y * μ x else 0 := by
      intro c
      simp only [hm]
      rw [Finset.sum_filter, sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro x _
      by_cases h1 : c ∈ P x <;> by_cases h2 : c ∈ P y <;> simp [h1, h2]
    simp_rw [this]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_ite_mem, univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have e2 : Q ^ 2 = ∑ y, μ y * ∑ x, μ x * (√((#(P x) : ℝ) + 1) * √((#(P y) : ℝ) + 1)) := by
    rw [sq, hQ, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    ring
  rw [e1, e2]
  have addOne : (∑ y, μ y * ∑ x, μ x * ((#(P x ∩ P y) : ℝ) + 1)) =
      (∑ y, μ y * ∑ x, μ x * #(P x ∩ P y)) + 1 := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, h1, mul_add, mul_one, Finset.sum_add_distrib, h1]
  rw [← addOne]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hr x y) (hμ x)) (hμ y)

open Classical in
/-- Minimality: deleting the neighbourhood of an independent set. -/
lemma delete_independent {A : ℝ} (χ : V → V → Fin k) (hχ : ∀ x y, χ x y = χ y x)
    (h5 : ∀ c, NoC5 (colG χ c))
    (ih : ∀ (V' : Type) [Fintype V'] [DecidableEq V'], Fintype.card V' < Fintype.card V →
      ∀ χ' : V' → V' → Fin k, (∀ x y, χ' x y = χ' y x) → (∀ c, NoC5 (colG χ' c)) →
        ∑ x, 1 / cost #(pal χ' x) ≤ A)
    (hbig : A < ∑ x, 1 / cost #(pal χ x)) (c : Fin k) (S : Finset V)
    (hS : ∀ x ∈ S, ∃ y, (colG χ c).Adj x y) (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ (colG χ c).Adj x y) :
    ∑ x ∈ S, factor #(pal χ x) * (1 / cost #(pal χ x)) ≤
      ∑ x with (x ∈ S ∨ ∃ y ∈ S, (colG χ c).Adj y x), 1 / cost #(pal χ x) := by
  have hw : ∀ d, (0 : ℝ) < 1 / cost d := fun d => one_div_pos.mpr (cost_pos d)
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · simp
  set D : Finset V := {x | ∃ y ∈ S, (colG χ c).Adj y x} with hD
  have memD : ∀ x, x ∈ D ↔ ∃ y ∈ S, (colG χ c).Adj y x := by intro x; simp [hD]
  obtain ⟨t, ht⟩ := hS s hs
  have htD : t ∈ D := (memD t).mpr ⟨s, hs, ht⟩
  have hSD : Disjoint S D := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, hyx⟩ := (memD x).mp hx'
    exact hind y hy x hx hyx
  have hlt : Fintype.card {x // x ∉ D} < Fintype.card V := Fintype.card_subtype_lt (x := t) (by simpa)
  let χ' : {x // x ∉ D} → {x // x ∉ D} → Fin k := fun x y => χ x y
  have h2 := ih {x // x ∉ D} hlt χ' (fun x y => hχ _ _) (by
    intro c a b c' d e h1 h2 h3 h4 h5' a1 a2 a3 a4 a5
    have lift : ∀ x y : {x // x ∉ D}, (colG χ' c).Adj x y → (colG χ c).Adj x y :=
      fun x y h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩
    have ne : ∀ x y : {x // x ∉ D}, x ≠ y → (x : V) ≠ y := fun x y h e => h (Subtype.ext e)
    exact h5 c a b c' d e (ne _ _ h1) (ne _ _ h2) (ne _ _ h3) (ne _ _ h4) (ne _ _ h5')
      (lift _ _ a1) (lift _ _ a2) (lift _ _ a3) (lift _ _ a4) (lift _ _ a5))
  have hpal : ∀ x : {x // x ∉ D}, pal χ' x ⊆ pal χ x := by
    intro x c' hc'
    obtain ⟨y, h1, h2⟩ := mem_pal.mp hc'
    exact mem_pal.mpr ⟨y, fun e => h1 (Subtype.ext e), h2⟩
  let g : V → ℝ := fun x => if x ∈ S then factor #(pal χ x) * (1 / cost #(pal χ x)) else
    1 / cost #(pal χ x)
  have h3 : ∀ x : {x // x ∉ D}, g x ≤ 1 / cost #(pal χ' x) := by
    intro x
    by_cases hx : (x : V) ∈ S
    · simp only [g, hx, ite_true]
      have hc : c ∈ pal χ x := (mem_pal_iff_adj hχ).mpr (hS x hx)
      have hc' : c ∉ pal χ' x := by
        intro hc'
        obtain ⟨y, h1, h2⟩ := mem_pal.mp hc'
        apply y.2
        rw [memD]
        exact ⟨x, hx, fun e => h1 (Subtype.ext e.symm), h2, by rw [hχ]; exact h2⟩
      have h4 : #(pal χ' x) < #(pal χ x) :=
        card_lt_card ⟨hpal x, fun h => hc' (h hc)⟩
      obtain ⟨d, hd⟩ : ∃ d, #(pal χ x) = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
      rw [hd, cost_succ]
      have h6 : factor (d + 1) * (1 / (cost d * factor (d + 1))) = 1 / cost d := by
        have := (factor_pos (d + 1)).ne'
        have := (cost_pos d).ne'
        field_simp
      rw [h6]
      exact one_div_le_one_div_of_le (cost_pos _) (cost_mono (by omega))
    · simp only [g, hx, ite_false]
      exact one_div_le_one_div_of_le (cost_pos _) (cost_mono (card_le_card (hpal x)))
  have h4 : ∑ x with x ∉ D, g x ≤ A := by
    rw [Finset.sum_subtype (p := fun x => x ∉ D) _ (by simp) g]
    exact (Finset.sum_le_sum fun x _ => h3 x).trans h2
  have h6 : ∑ x with x ∉ D, g x = ∑ x ∈ S, factor #(pal χ x) * (1 / cost #(pal χ x)) +
      ∑ x with ¬ (x ∈ S ∨ x ∈ D), 1 / cost #(pal χ x) := by
    have : ({x | x ∉ D} : Finset V) = S ∪ univ.filter (fun x => ¬ (x ∈ S ∨ x ∈ D)) := by
      ext x
      have := fun h : x ∈ S => Finset.disjoint_left.mp hSD h
      simp only [mem_filter, mem_univ, true_and, mem_union]
      tauto
    rw [this, Finset.sum_union]
    · congr 1
      · exact Finset.sum_congr rfl fun x hx => by simp [g, hx]
      · apply Finset.sum_congr rfl
        intro x hx
        simp only [mem_filter, mem_univ, true_and, not_or] at hx
        simp [g, hx.1]
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_filter, mem_univ, true_and, not_or] at hx'
      exact hx'.1 hx
  have h7 := Finset.sum_filter_add_sum_filter_not univ (fun x => x ∈ S ∨ x ∈ D)
    fun x => 1 / cost #(pal χ x)
  simp only [memD] at h4 h6 h7
  linarith


open Classical in
/-- The weighted form of the five-cycle bound. -/
theorem pentagon_weight (hk : 1 ≤ k) (n : ℕ) : ∀ (V : Type) [Fintype V] [DecidableEq V],
    Fintype.card V = n → ∀ χ : V → V → Fin k, (∀ x y, χ x y = χ y x) →
      (∀ c, NoC5 (colG χ c)) → ∑ x, 1 / cost #(pal χ x) ≤ 10 ^ 6 * (k : ℝ) ^ 4 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ hV χ hχ h5
  by_contra hbig
  push Not at hbig
  set A : ℝ := 10 ^ 6 * (k : ℝ) ^ 4 with hA
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hA1 : 1 ≤ A := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
    rw [hA]; linarith
  set w : V → ℝ := fun x => 1 / cost #(pal χ x) with hw
  have hw0 : ∀ x, 0 < w x := fun x => one_div_pos.mpr (cost_pos _)
  have hw1 : ∀ x, w x ≤ 1 := fun x => (div_le_one (cost_pos _)).mpr (one_le_cost _)
  set Z := ∑ x, w x with hZ
  have hZ0 : 0 < Z := by linarith
  have hdk : ∀ x, (#(pal χ x) : ℝ) ≤ k := by
    intro x
    have := card_le_univ (pal χ x)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  let μ : V → ℝ := fun x => w x / Z
  let ν : V → ℝ := fun x => factor #(pal χ x) * μ x
  have hμ : ∀ x, 0 < μ x := fun x => div_pos (hw0 x) hZ0
  have hν : ∀ x, 0 < ν x := fun x => mul_pos (factor_pos _) (hμ x)
  have hμ1 : ∑ x, μ x = 1 := by
    simp only [μ]; rw [← Finset.sum_div]; exact div_self hZ0.ne'
  have hsk : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.mpr hk1
  have cap : ∀ x, factor #(pal χ x) ≤ 3 * √k := by
    intro x
    have hs : √((#(pal χ x) : ℝ) + 1) ≤ 2 * √k := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith [hdk x]
    unfold factor
    linarith
  set τ : ℝ := 3 * √k / A with hτd
  have hτ0 : 0 ≤ τ := by positivity
  have hτ : ∀ x, ν x ≤ τ := by
    intro x
    have h1 : μ x ≤ 1 / A := div_le_div₀ zero_le_one (hw1 x) (by linarith) hbig.le
    have h2 := cap x
    calc ν x ≤ 3 * √k * (1 / A) := mul_le_mul h2 h1 (hμ x).le (by positivity)
      _ = τ := by rw [hτd]; ring
  have H1 : ∀ c, ∀ S : Finset V, (∀ x ∈ S, ∃ y, (colG χ c).Adj x y) →
      (∀ x ∈ S, ∀ y ∈ S, ¬ (colG χ c).Adj x y) →
      ∑ x ∈ S, ν x ≤ ∑ x with (x ∈ S ∨ ∃ y ∈ S, (colG χ c).Adj y x), μ x := by
    intro c S hS hS'
    have := delete_independent (A := A) χ hχ h5 (fun V' _ _ hc χ' h1 h2 =>
      ih _ (hV ▸ hc) V' rfl χ' h1 h2) hbig c S hS hS'
    have h1 : ∑ x ∈ S, ν x = (∑ x ∈ S, factor #(pal χ x) * (1 / cost #(pal χ x))) / Z := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by simp only [ν, μ, hw]; ring
    simp only [μ]
    rw [h1, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right this hZ0.le
  have hHm := fun c => transpose_bound (h5 c) μ ν (fun x => (hμ x).le) hν τ hτ0 hτ (H1 c)
    (∑ x with (∃ y, (colG χ c).Adj x y), μ x) rfl
  simp only [← mem_pal_iff_adj hχ] at hHm
  set Q := ∑ x, √((#(pal χ x) : ℝ) + 1) * μ x with hQ
  have hpa := palette (pal χ) μ (fun x => (hμ x).le) hμ1
  rw [← hQ] at hpa
  set W := ∑ x, ν x with hW
  have hWQ : W = Q + 1 / 2 := by
    rw [hW, hQ]
    have : ∀ x, ν x = √((#(pal χ x) : ℝ) + 1) * μ x + 1 / 2 * μ x := fun x => by
      simp only [ν, factor]; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hμ1, mul_one]
  have hW3 : W ≤ 3 * √k := by
    calc W ≤ ∑ x, 3 * √k * μ x :=
             Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (cap x) (hμ x).le
         _ = _ := by rw [← Finset.mul_sum, hμ1, mul_one]
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun x _ => (hν x).le
  have hcover : W * (W - 1) ≤ (∑ c, ∑ x, ∑ y, if (colG χ c).Adj x y then ν x * (ν y - μ y) else 0) + τ * W := by
    have e1 : (∑ c, ∑ x, ∑ y, if (colG χ c).Adj x y then ν x * (ν y - μ y) else 0) =
        ∑ x, ∑ y, if x ≠ y then ν x * (ν y - μ y) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [Finset.sum_eq_single (χ x y)]
        · rw [ite_eq_left (show (colG χ (χ x y)).Adj x y from ⟨hxy, rfl, hχ y x⟩), ite_eq_left hxy]
        · intro c _ hc
          rw [ite_eq_right]
          rintro ⟨-, h, -⟩
          exact hc h.symm
        · simp
    have e2 : W * (W - 1) = (∑ x, ∑ y, if x ≠ y then ν x * (ν y - μ y) else 0) + ∑ x, ν x * (ν x - μ x) := by
      rw [hW, ← hμ1, ← Finset.sum_sub_distrib, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      have : ∀ y, ν x * (ν y - μ y) = (if x ≠ y then ν x * (ν y - μ y) else 0) + if x = y then ν x * (ν y - μ y) else 0 := by
        intro y; by_cases h : x = y <;> simp [h]
      rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp
    rw [e1, e2]
    apply add_le_add_right
    rw [hW, Finset.mul_sum]
    apply sum_le_sum
    intro x _
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (hμ x).le) (hν x).le).trans
      (mul_le_mul_of_nonneg_right (hτ x) (hν x).le)
  have hsum := Finset.sum_le_sum (s := univ) fun c _ => hHm c
  rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hkk : √(k : ℝ) * √k = k := Real.mul_self_sqrt (by linarith)
  have hk0 : (0 : ℝ) < k := by linarith
  have hroot : √(2 * τ * W ^ 3) ≤ 2 / 100 / k := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h1 : 2 * τ * W ^ 3 ≤ 2 * τ * (3 * √k) ^ 3 := by gcongr
    refine h1.trans ?_
    have h2 : 2 * τ * (3 * √k) ^ 3 = 162 * (√k * √k) * (√k * √k) / A := by rw [hτd]; ring
    rw [h2, hkk, hA, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ (k : ℝ) ^ 4 := by positivity
    nlinarith
  have hτW : τ * W ≤ 1 / 4 := by
    have h1 : τ * W ≤ τ * (3 * √k) := mul_le_mul_of_nonneg_left hW3 hτ0
    refine h1.trans ?_
    have h2 : τ * (3 * √k) = 9 * (√k * √k) / A := by rw [hτd]; ring
    rw [h2, hkk, div_le_iff₀ (by linarith), hA]
    have : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hk1 (by norm_num)
    linarith
  have h8 : (k : ℝ) * (8 * √(2 * τ * W ^ 3)) ≤ 1 / 4 := by
    calc (k : ℝ) * (8 * √(2 * τ * W ^ 3)) ≤ k * (8 * (2 / 100 / k)) := by gcongr
      _ = 16 / 100 := by field_simp; norm_num
      _ ≤ 1 / 4 := by norm_num
  have : W * (W - 1) = Q ^ 2 - 1 / 4 := by rw [hWQ]; ring
  linarith

open SimpleGraph in
/-- **The five-cycle upper bound**, product form:
`R_k(C_5) ≤ 1 + 10^6 k^4 ∏_{j=1}^k (√(j+1) + 1/2)` for every positive `k`. -/
theorem ramsey_five (k : ℕ) (hk : 1 ≤ k) :
    (multicolorRamsey k (cycleGraph 5) : ℝ) ≤
      1 + 10 ^ 6 * (k : ℝ) ^ 4 * ∏ j ∈ Finset.Icc 1 k, (√((j : ℝ) + 1) + 1/2) := by
  classical
  change _ ≤ 1 + 10 ^ 6 * (k : ℝ) ^ 4 * cost k
  set M := 10 ^ 6 * (k : ℝ) ^ 4 * cost k with hM
  have hM0 : 0 ≤ M := by have := cost_pos k; positivity
  have hle : multicolorRamsey k (cycleGraph 5) ≤ ⌊M⌋₊ + 1 := by
    apply multicolorRamsey_le_of_fun (by omega)
    intro χ hχ
    by_contra hno
    push Not at hno
    have h5 : ∀ c, NoC5 (colG χ c) := by
      intro c a b c' d e h1 h2 h3 h4 h6 a1 a2 a3 a4 a5
      obtain ⟨u, v, huv, hne⟩ := hno c ![a, b, c', d, e] (by
        intro i j hij
        have := a1.1; have := a2.1; have := a3.1; have := a4.1; have := a5.1
        fin_cases i <;> fin_cases j <;> simp_all)
      apply hne
      rw [cycleGraph_adj] at huv
      fin_cases u <;> fin_cases v <;>
        first
        | exact a1.2.1 | exact a1.2.2 | exact a2.2.1 | exact a2.2.2 | exact a3.2.1
        | exact a3.2.2 | exact a4.2.1 | exact a4.2.2 | exact a5.2.1 | exact a5.2.2
        | (exfalso; revert huv; decide)
    have h6 := pentagon_weight hk _ (Fin (⌊M⌋₊ + 1)) rfl χ hχ h5
    have h7 : ∑ x : Fin (⌊M⌋₊ + 1), 1 / cost k ≤ ∑ x, 1 / cost #(pal χ x) := by
      apply Finset.sum_le_sum
      intro x _
      apply one_div_le_one_div_of_le (cost_pos _) (cost_mono _)
      simpa using card_le_univ (pal χ x)
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at h7
    have h8 := h7.trans h6
    rw [div_le_iff₀ (cost_pos k), ← hM] at h8
    have h9 := Nat.lt_floor_add_one M
    push_cast at h8
    linarith
  calc (multicolorRamsey k (cycleGraph 5) : ℝ) ≤ ((⌊M⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hle
    _ ≤ 1 + M := by push_cast; have := Nat.floor_le hM0; linarith


end Pentagon
