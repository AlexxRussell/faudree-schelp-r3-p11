module

public import R3P11.HostBase
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

open SimpleGraph
namespace P11
def orderedEdgesIn {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card

/-- Number of edges between disjoint vertex sets `S` and `T`. -/
def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card

lemma crossEdges_eq_sum_deg {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossEdges G S T = ∑ u ∈ S, (T.filter (G.Adj u)).card := by
  unfold crossEdges
  have hbi : (S ×ˢ T).filter (fun p => G.Adj p.1 p.2) =
      S.biUnion (fun u => (T.filter (G.Adj u)).map
        ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨⟨hx, hy⟩, hadj⟩; exact ⟨x, hx, y, ⟨hy, hadj⟩, rfl⟩
    · rintro ⟨u', hu', v', ⟨hv', hadj⟩, heq⟩
      have h1 : u' = x := (Prod.mk.inj heq).1
      have h2 : v' = y := (Prod.mk.inj heq).2
      subst h1; subst h2; exact ⟨⟨hu', hv'⟩, hadj⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => Finset.card_map _
  · intro u1 _ u2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_map] at h1 h2
    obtain ⟨_, _, heq1⟩ := h1; obtain ⟨_, _, heq2⟩ := h2
    exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)

lemma two_mul_edgeFinset_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card = orderedEdgesIn G Finset.univ := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  change ∑ v : V, G.degree v = crossEdges G Finset.univ Finset.univ
  rw [crossEdges_eq_sum_deg]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← G.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]

lemma crossEdges_comm {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossEdges G S T = crossEdges G T S := by
  unfold crossEdges
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p1 _ p2 _ h; rw [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, hp.2.symm], rfl⟩

lemma orderedEdgesIn_indep_eq_zero {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    orderedEdgesIn G S = 0 := by
  unfold orderedEdgesIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  have hp' := Finset.mem_product.mp hp
  exact hind p.1 hp'.1 p.2 hp'.2

lemma orderedEdgesIn_union_disjoint {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hdisj : Disjoint S T) :
    orderedEdgesIn G (S ∪ T) = orderedEdgesIn G S + 2 * crossEdges G S T + orderedEdgesIn G T := by
  unfold orderedEdgesIn crossEdges
  have h1 : (S ∪ T) ×ˢ (S ∪ T) = (S ×ˢ S) ∪ (S ×ˢ T) ∪ (T ×ˢ S) ∪ (T ×ˢ T) := by
    ext ⟨u, v⟩; simp only [Finset.mem_product, Finset.mem_union]; tauto
  have hf : ∀ A B : Finset (V × V), Disjoint A B →
      ((A ∪ B).filter (fun p => G.Adj p.1 p.2)).card =
      (A.filter (fun p => G.Adj p.1 p.2)).card + (B.filter (fun p => G.Adj p.1 p.2)).card := by
    intro A B hAB
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter hAB
  have hd_ss_st : Disjoint (S ×ˢ S) (S ×ˢ T) := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1).2 (Finset.mem_product.mp h2).2
  have hd_1_ts : Disjoint ((S ×ˢ S) ∪ (S ×ˢ T)) (T ×ˢ S) := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    have huT := (Finset.mem_product.mp h2).1
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1a).1 huT
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1b).1 huT
  have hd_2_tt : Disjoint ((S ×ˢ S) ∪ (S ×ˢ T) ∪ (T ×ˢ S)) (T ×ˢ T) := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    have huT := (Finset.mem_product.mp h2).1
    have hvT := (Finset.mem_product.mp h2).2
    rcases Finset.mem_union.mp h1 with h1a | h1c
    · rcases Finset.mem_union.mp h1a with h1aa | h1ab
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1aa).1 huT
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1ab).1 huT
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1c).2 hvT
  rw [h1, hf _ _ hd_2_tt, hf _ _ hd_1_ts, hf _ _ hd_ss_st]
  have hsym : ((T ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card =
      ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card := crossEdges_comm G T S
  omega

lemma crossEdges_union_left {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S1 S2 T : Finset V} (hdisj : Disjoint S1 S2) :
    crossEdges G (S1 ∪ S2) T = crossEdges G S1 T + crossEdges G S2 T := by
  rw [crossEdges_eq_sum_deg, crossEdges_eq_sum_deg, crossEdges_eq_sum_deg, Finset.sum_union hdisj]

lemma crossEdges_union_right {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T1 T2 : Finset V} (hdisj : Disjoint T1 T2) :
    crossEdges G S (T1 ∪ T2) = crossEdges G S T1 + crossEdges G S T2 := by
  rw [crossEdges_comm, crossEdges_union_left G hdisj, crossEdges_comm, crossEdges_comm G T2 S]

lemma crossEdges_le_card_mul_card {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossEdges G S T ≤ S.card * T.card := by
  unfold crossEdges
  calc ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card
      ≤ (S ×ˢ T).card := Finset.card_filter_le _ _
    _ = S.card * T.card := Finset.card_product S T

open Finset

abbrev Ind {W : Type} (H : SimpleGraph W) (S : Finset W) :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v

def edges {W : Type} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (S : Finset W) := orderedEdgesIn G S / 2
abbrev deg {W : Type} (G : SimpleGraph W) [DecidableRel G.Adj]
    (S : Finset W) (x : W) := (S.filter (G.Adj x)).card

section Counts
variable {W T : Type} [DecidableEq W] [DecidableEq T] (H : SimpleGraph W)
  [DecidableRel H.Adj]

lemma image_edges (f : T → W) (hf : Function.Injective f) (A : Finset T) :
    orderedEdgesIn H (A.image f) = orderedEdgesIn (H.comap f) A := by
  unfold orderedEdgesIn
  symm
  apply card_bij (fun p _ => (f p.1, f p.2))
  · intro p hp
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp hp).1,
      mem_image_of_mem _ (mem_product.mp hp).2⟩, h⟩
  · intro p _ q _ h
    exact Prod.ext (hf (Prod.mk.inj h).1) (hf (Prod.mk.inj h).2)
  · rintro ⟨x,y⟩ h
    obtain ⟨h, ha⟩ := mem_filter.mp h
    obtain ⟨hx, hy⟩ := mem_product.mp h
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
    exact ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ha',hb'⟩, ha⟩, rfl⟩

lemma image_val (A : Finset W) :
    (univ : Finset A).image Subtype.val = A := by ext; simp

lemma double (A : Finset W) : 2 * edges H A = orderedEdgesIn H A := by
  have h := image_edges H (@Subtype.val W (· ∈ A)) Subtype.val_injective univ
  rw [image_val, ← two_mul_edgeFinset_card] at h
  unfold edges
  omega

lemma on_image [Fintype T] (f : T → W) (hf : Function.Injective f) :
    edges H (univ.image f) = (H.comap f).edgeFinset.card := by
  rw [edges, image_edges H f hf, ← two_mul_edgeFinset_card]; omega

lemma on_all [Fintype W] : edges H univ = H.edgeFinset.card := by
  rw [edges, ← two_mul_edgeFinset_card]; omega

lemma split_edges {A B : Finset W} (hd : Disjoint A B) :
    edges H (A ∪ B) = edges H A + edges H B + crossEdges H A B := by
  have h := orderedEdgesIn_union_disjoint H hd
  rw [← double, ← double, ← double] at h
  omega

lemma split_sub {A B : Finset W} (h : A ⊆ B) :
    edges H B = edges H A + edges H (B \ A) + crossEdges H (B \ A) A := by
  rw [crossEdges_comm, ← split_edges H disjoint_sdiff, union_sdiff_of_subset h]

lemma no_edges {A : Finset W} (h : Ind H A) : edges H A = 0 := by
  rw [edges, orderedEdgesIn_indep_eq_zero H h]

lemma cut_bound {A B : Finset W} {k : ℕ} (h : ∀ x ∈ A, deg H B x ≤ k) :
    crossEdges H A B ≤ A.card * k := by
  rw [crossEdges_eq_sum_deg]
  simpa using (sum_le_sum h : ∑ x ∈ A, deg H B x ≤ ∑ _ ∈ A, k)

lemma erase_edges {A : Finset W} {x : W} (hx : x ∈ A) :
    edges H A = edges H (A.erase x) + deg H A x := by
  have h := split_edges H (disjoint_singleton_left.mpr (notMem_erase x A))
  have h0 : edges H {x} = 0 := no_edges H (by simp [Ind])
  have he : (A.erase x).filter (H.Adj x) = A.filter (H.Adj x) := by
    ext y; simp only [mem_filter, mem_erase]; exact ⟨fun h => ⟨h.1.2,h.2⟩,
      fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  rw [singleton_union, insert_erase hx,h0,zero_add,crossEdges_eq_sum_deg,sum_singleton,he] at h
  exact h

omit [DecidableEq T] in
lemma deg_image (f : T → W) (hf : Function.Injective f) (A : Finset T) (x : W) :
    deg H (A.image f) x = (A.filter (fun i => H.Adj x (f i))).card := by
  rw [deg,filter_image,card_image_of_injective _ hf]

omit [DecidableEq W] in
lemma deg_le (S : Finset W) (x : W) : deg H S x ≤ S.card := card_filter_le _ _

omit [DecidableEq W] in
lemma deg_mono {A B : Finset W} (h : A ⊆ B) (x : W) :
    deg H A x ≤ deg H B x := card_le_card (filter_subset_filter _ h)

lemma deg_union {A B : Finset W} (hd : Disjoint A B) (x : W) :
    deg H (A ∪ B) x = deg H A x + deg H B x := by
  rw [deg,filter_union,card_union_of_disjoint (disjoint_filter_filter hd)]

lemma deg_add {A B : Finset W} (h : A ⊆ B) (x : W) :
    deg H B x ≤ deg H A x + (B.card - A.card) := by
  have a := deg_union H (disjoint_sdiff : Disjoint A (B \ A)) x
  rw [union_sdiff_of_subset h] at a
  rw [a, ← card_sdiff_of_subset h]
  exact Nat.add_le_add_left (deg_le H _ _) _

lemma complete_bound (A : Finset W) : 2 * edges H A ≤ A.card * (A.card - 1) := by
  rw [double]
  apply cut_bound H
  intro x hx
  rw [← card_erase_of_mem hx]
  exact card_le_card fun y hy => mem_erase.mpr
    ⟨(mem_filter.mp hy).2.ne.symm,(mem_filter.mp hy).1⟩

end Counts
end P11
