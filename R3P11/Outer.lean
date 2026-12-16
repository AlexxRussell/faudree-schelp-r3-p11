module

public import R3P11.OuterBase

@[expose] public section

namespace P11
open Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {P Q R : Finset V} {x : V}

namespace Outer

omit [DecidableRel G.Adj] in
/-- Each component after removing a vertex has a neighbor of that vertex. -/
private theorem contact (con : Conn G Q) (hx : x ∈ Q) (sub : R ⊆ Q.erase x)
    (ne : R.Nonempty) (sep : ∀ u ∈ R, ∀ v ∈ Q.erase x \ R, ¬ G.Adj u v) :
    ∃ y ∈ R, G.Adj x y := by
  have nx : x ∉ R := fun h => notMem_erase x Q (sub h)
  obtain ⟨u, hu, v, hv, e⟩ := con R (sub.trans (erase_subset x Q)) ne
    (fun eq => nx (eq.symm ▸ hx))
  by_cases eq : v = x
  · exact ⟨u, hu, eq ▸ e.symm⟩
  · obtain ⟨vq,nv⟩ := mem_sdiff.mp hv
    exact (sep u hu v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨eq,vq⟩,nv⟩) e).elim

omit [DecidableRel G.Adj] in
/-- If no path of two edges starts at x, the component is a star. -/
private theorem star (con : Conn G Q) (hx : x ∈ Q)
    (short : ∀ y ∈ Q, ∀ z ∈ Q, G.Adj x y → G.Adj y z → z = x) :
    (∀ y ∈ Q.erase x, G.Adj x y) ∧ Ind G (Q.erase x) := by
  classical
  let S := insert x (Q.filter (G.Adj x))
  have eq : S = Q := by
    by_contra ne
    obtain ⟨u,hu,v,hv,e⟩ := con S (insert_subset_iff.mpr ⟨hx,filter_subset _ _⟩)
      ⟨x, mem_insert_self _ _⟩ ne
    obtain ⟨vq, vn⟩ := mem_sdiff.mp hv
    apply vn
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_insert_of_mem (mem_filter.mpr ⟨vq,e⟩)
    · obtain ⟨uq, xu⟩ := mem_filter.mp hu
      exact mem_insert.mpr (.inl (short _ uq _ vq xu e))
  have all : ∀ y ∈ Q.erase x, G.Adj x y := by
    intro y hy
    obtain ⟨ne,yq⟩ := mem_erase.mp hy
    have ys : y ∈ S := by rw [eq]; exact yq
    exact (mem_filter.mp ((mem_insert.mp ys).resolve_left ne)).2
  refine ⟨all, fun y hy z hz e => (mem_erase.mp hz).1 ?_⟩
  exact short y (mem_erase.mp hy).2 z (mem_erase.mp hz).2 (all y hy) e

private theorem star_edges (hx : x ∈ Q) (ind : Ind G (Q.erase x)) :
    edges G Q + 1 ≤ Q.card := by
  have bound : deg G Q x ≤ (Q.erase x).card := by
    apply card_le_card
    intro y hy
    obtain ⟨yq,e⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨e.ne.symm,yq⟩
  rw [erase_edges G hx, no_edges G ind]
  have := card_erase_add_one hx
  omega

private theorem root_eq (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (hx : x ∈ Q)
    (nx : x ∉ P) :
    edges G Q + crossEdges G Q P =
      edges G (Q.erase x) + crossEdges G (Q.erase x) (insert x P) + deg G P x := by
  have dis := disjoint_singleton_right.mpr (notMem_erase x Q)
  have cut := crossEdges_union_left G (T := P) dis
  rw [union_singleton, insert_erase hx, crossEdges_eq_sum_deg G {x}, sum_singleton] at cut
  have both := crossEdges_union_right G (S := Q.erase x) (disjoint_singleton_right.mpr nx)
  rw [union_singleton, crossEdges_comm G (Q.erase x) {x}] at both
  have ed := split_edges G dis.symm
  rw [singleton_union, insert_erase hx, no_edges G (show Ind G {x} by simp [Ind])] at ed
  change edges G Q + crossEdges G Q P = _ + _ + (P.filter (G.Adj x)).card
  omega

/-- A depth-two root permits only stars after its deletion. A second
attachment to the same star produces a triangle. If the graph has more
vertices, one of the two attachments then has a strictly smaller weight. -/
private theorem depth_two (con : Conn G Q) (hx : x ∈ Q) (nx : x ∉ P)
    (m : ℕ) (cap : ∀ y ∈ Q, deg G P y ≤ m)
    (short : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
      G.Adj x a → G.Adj a b → G.Adj b c → b ≠ x → c ≠ x → c ≠ a → False)
    (strict : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
      G.Adj a b → G.Adj b x → G.Adj x c → a ≠ x → a ≠ c → b ≠ c → deg G P a < m) :
    edges G Q + crossEdges G Q P ≤ (m+1) * Q.card := by
  by_cases small : Q.card ≤ 3
  · have lim := complete_bound G Q
    have le := cut_bound G cap
    have : Q.card * (Q.card - 1) ≤ Q.card * 2 :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.add_mul, one_mul, Nat.mul_comm m]
    omega
  have bound : edges G (Q.erase x) + crossEdges G (Q.erase x) (insert x P) ≤
      (m+1) * (Q.erase x).card := by
    apply piece_bound
    intro R sub ne rc sep
    obtain ⟨y,yr,xy⟩ := contact con hx sub ne sep
    have rq : R ⊆ Q := sub.trans (erase_subset x Q)
    have dx : ∀ z ∈ R, z ≠ x := fun z hz => (mem_erase.mp (sub hz)).1
    obtain ⟨leaf,ind⟩ := star rc yr (by
      intro b hb c hc yb bc
      by_contra cy
      exact short _ (rq yr) _ (rq hb) _ (rq hc) xy yb bc (dx _ hb) (dx _ hc) cy)
    have es := star_edges yr ind
    have cp : ∀ a ∈ R, deg G P a ≤ m := fun a ha => cap _ (rq ha)
    have cut := crossEdges_union_right G (S := R) (disjoint_singleton_right.mpr nx)
    rw [union_singleton,crossEdges_comm G R {x},crossEdges_eq_sum_deg G {x},sum_singleton] at cut
    rw [cut, Nat.add_mul, one_mul, Nat.mul_comm m]
    by_cases one : (R.filter (G.Adj x)).card ≤ 1
    · have := cut_bound G cp
      omega
    obtain ⟨a,af,ay⟩ := exists_mem_ne (show 1 < (R.filter (G.Adj x)).card by omega) y
    obtain ⟨ar,xa⟩ := mem_filter.mp af
    have ya := leaf a (mem_erase.mpr ⟨ay,ar⟩)
    have two : R.card ≤ 2 := by
      have incl : R ⊆ {a,y} := by
        intro z hz
        by_contra bad
        simp only [mem_insert, mem_singleton, not_or] at bad
        exact short _ (rq ar) _ (rq yr) _ (rq hz) xa ya.symm
          (leaf _ (mem_erase.mpr ⟨bad.2,hz⟩)) (dx _ yr) (dx _ hz) bad.1
      exact (card_le_card incl).trans (card_pair ay).le
    have proper : insert x R ≠ Q := by
      intro eq
      have := card_insert_le x R
      rw [eq] at this
      omega
    obtain ⟨u,hu,v,hv,e⟩ := con (insert x R) (insert_subset_iff.mpr ⟨hx,rq⟩)
      ⟨x,mem_insert_self _ _⟩ proper
    obtain ⟨vq,vn⟩ := mem_sdiff.mp hv
    simp only [mem_insert, not_or] at vn
    have xv : G.Adj x v := by
      rcases mem_insert.mp hu with rfl | hu
      · exact e
      · exact (sep _ hu _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨vn.1,vq⟩,vn.2⟩) e).elim
    have lt := strict _ (rq ar) _ (rq yr) _ vq ya.symm xy.symm xv (dx _ ar)
      (fun eq => vn.2 (eq ▸ ar)) (fun eq => vn.2 (eq ▸ yr))
    have st : crossEdges G R P < R.card * m := by
      rw [crossEdges_eq_sum_deg]
      simpa using (sum_lt_sum cp ⟨a,ar,lt⟩ : ∑ z ∈ R, deg G P z < ∑ _ ∈ R, m)
    have := card_filter_le R (G.Adj x)
    omega
  rw [root_eq G P hx nx, ← card_erase_add_one hx, Nat.mul_add, Nat.mul_one]
  have := cap x hx
  omega

private abbrev Depth (G : SimpleGraph V) [DecidableRel G.Adj] (P Q : Finset V) :=
  ∀ (x : V) (l : List V), (x::l).Nodup → (x::l).IsChain G.Adj →
    (∀ y ∈ x::l, y ∈ Q) → 0 < deg G P x → deg G P x + l.length ≤ 4

/-- Starting at a vertex with one path neighbor, no path has four edges.
Each component after deleting the start has depth at most two, weighted
by incidences back to the start. -/
private theorem one (con : Conn G Q) (hx : x ∈ Q) (dep : Depth G P Q)
    (pos : 0 < deg G P x) (cap : ∀ y ∈ Q, deg G P y ≤ 1) :
    edges G Q + crossEdges G Q P ≤ 3 * Q.card := by
  have bound : edges G (Q.erase x) + crossEdges G (Q.erase x) {x} ≤ 2 * (Q.erase x).card := by
    apply piece_bound
    intro R sub ne rc sep
    obtain ⟨y,yr,xy⟩ := contact con hx sub ne sep
    have rq : R ⊆ Q := sub.trans (erase_subset x Q)
    have dx : ∀ z ∈ R, x ≠ z := fun z hz => (mem_erase.mp (sub hz)).1.symm
    have no : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ d ∈ R,
        G.Adj x a → G.Adj a b → G.Adj b c → G.Adj c d →
        a ≠ c → a ≠ d → b ≠ d → False := by
      intro a ha b hb c hc d hd xa ab bc cd ac ad bd
      have h := dep x [a,b,c,d]
        (by simp [dx a ha,dx b hb,dx c hc,dx d hd,ab.ne,ac,ad,bc.ne,bd,cd.ne])
        (by simp [xa,ab,bc,cd])
        (by simp [hx,rq ha,rq hb,rq hc,rq hd]) pos
      change deg G P x + 4 ≤ 4 at h
      omega
    apply depth_two rc yr (show y ∉ ({x} : Finset V) by simp [(dx y yr).symm]) 1
    · intro a _
      exact (deg_le G _ _).trans (card_singleton _).le
    · intro a ha b hb c hc ya ab bc by' cy ca
      exact no _ yr _ ha _ hb _ hc xy ya ab bc by'.symm cy.symm ca.symm
    · intro a ha b hb c hc ab by' yc ay ac bc
      by_contra! bad
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (({x} : Finset V).filter (G.Adj a)).card from bad)
      obtain ⟨eq,az⟩ := mem_filter.mp hz
      rw [mem_singleton.mp eq] at az
      exact no _ ha _ hb _ yr _ hc az.symm ab by' yc ay ac bc
  have ed := split_edges G (disjoint_singleton_right.mpr (notMem_erase x Q))
  rw [union_singleton,insert_erase hx,no_edges G (show Ind G {x} by simp [Ind])] at ed
  have := cut_bound G cap
  have := card_erase_add_one hx
  omega

private theorem two (con : Conn G Q) (hx : x ∈ Q) (dep : Depth G P Q)
    (nx : x ∉ P) (eq : deg G P x = 2) (cap : ∀ y ∈ Q, deg G P y ≤ 2) :
    edges G Q + crossEdges G Q P ≤ 3 * Q.card := by
  apply depth_two con hx nx 2 cap
  · intro a ha b hb c hc xa ab bc bx cx ca
    have h := dep x [a,b,c]
      (by simp [xa.ne,bx.symm,cx.symm,ab.ne,ca.symm,bc.ne])
      (by simp [xa,ab,bc]) (by simp [hx,ha,hb,hc]) (by omega)
    simp [eq] at h
  · intro a ha b hb c hc ab bx xc ax ac bc
    by_contra! bad
    have h := dep a [b,x,c]
      (by simp [ab.ne,ax,ac,bx.ne,bc,xc.ne])
      (by simp [ab,bx,xc]) (by simp [hx,ha,hb,hc]) (by omega)
    simp at h
    omega

private theorem three (con : Conn G Q) (hx : x ∈ Q) (dep : Depth G P Q)
    (size : 2 ≤ Q.card) (big : 3 ≤ deg G P x)
    (pair : ∀ x ∈ Q, ∀ y ∈ Q, G.Adj x y → deg G P x + deg G P y ≤ 5) :
    edges G Q + crossEdges G Q P ≤ 3 * Q.card := by
  obtain ⟨all,ind⟩ := star con hx (by
    intro y hy z hz xy yz
    by_contra zx
    have h := dep x [y,z] (by simp [xy.ne,Ne.symm zx,yz.ne])
      (by simp [xy,yz]) (by simp [hx,hy,hz]) (by omega)
    simp at h
    omega)
  have es := star_edges hx ind
  have cs := card_erase_add_one hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Q.erase x).card by omega)
  have xy := all _ hy
  have h := dep x [y] (by simp [xy.ne]) (by simp [xy])
    (by simp [hx,(mem_erase.mp hy).2]) (by omega)
  simp at h
  have cap : ∀ y ∈ Q.erase x, deg G P y ≤ 2 := by
    intro z hz
    have p := pair x hx z (mem_erase.mp hz).2 (all z hz)
    omega
  have := cut_bound G cap
  have cut := crossEdges_union_left G (T := P) (disjoint_singleton_right.mpr (notMem_erase x Q))
  rw [union_singleton, insert_erase hx, crossEdges_eq_sum_deg G {x}, sum_singleton] at cut
  change crossEdges G Q P = crossEdges G (Q.erase x) P + deg G P x at cut
  omega

end Outer

/-- Bound the total contribution of a nontrivial component outside a longest path. -/
theorem outer_bound (G : SimpleGraph V) [DecidableRel G.Adj] (P Q : Finset V)
    (conn : Conn G Q) (size : 2 ≤ Q.card) (att : ∃ x ∈ Q, ∃ y ∈ P, G.Adj x y)
    (dj : Disjoint Q P)
    (dep : ∀ (x : V) (l : List V), (x::l).Nodup → (x::l).IsChain G.Adj →
      (∀ y ∈ x::l, y ∈ Q) → 0 < deg G P x → deg G P x + l.length ≤ 4)
    (pair : ∀ x ∈ Q, ∀ y ∈ Q, G.Adj x y → deg G P x + deg G P y ≤ 5) :
    edges G Q + crossEdges G Q P ≤ 3 * Q.card := by
  obtain ⟨u,hu,v,hv,uv⟩ := att
  obtain ⟨x,hx,cap⟩ := exists_max_image Q (deg G P) ⟨u,hu⟩
  have pos : 0 < deg G P x := lt_of_lt_of_le
    (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,uv⟩⟩) (cap u hu)
  by_cases one : deg G P x ≤ 1
  · exact Outer.one conn hx dep pos (fun y hy => (cap y hy).trans one)
  by_cases two : deg G P x = 2
  · exact Outer.two conn hx dep (disjoint_left.mp dj hx) two
      (fun y hy => (cap y hy).trans two.le)
  exact Outer.three conn hx dep size (by omega) pair

end P11
