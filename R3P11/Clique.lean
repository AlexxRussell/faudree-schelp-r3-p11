module

public import R3P11.HostBase

@[expose] public section

/-! Two-color complete hosts.  A longest monochromatic path has two endpoints
adjacent in the other color to every exterior vertex. Every consecutive
internal pair also covers the exterior in that other color, by insertion.
Use two such pairs for common neighbors and up to two more for leaves. -/

namespace P11
namespace Clique

variable {V : Type}

private theorem five {X : Finset V} (h : 5 ≤ X.card) :
    ∃ a b c d e : V, [a,b,c,d,e].Nodup ∧ ∀ x ∈ [a,b,c,d,e], x ∈ X := by
  obtain ⟨Y, hY, hy⟩ := Finset.exists_subset_card_eq h
  have len : Y.toList.length = 5 := by rw [Finset.length_toList, hy]
  have nd := Y.nodup_toList
  have sub : ∀ x ∈ Y.toList, x ∈ X := fun x hx => hY (Finset.mem_toList.mp hx)
  generalize Y.toList = l at len nd sub
  match l with
  | [a,b,c,d,e] => exact ⟨a,b,c,d,e,nd,sub⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ =>
    simp at len

private theorem peel {t : List V} (h : 2 ≤ t.length) : ∃ u v l, t = u :: v :: l := by
  match t with
  | [] | [_] => simp at h
  | u::v::l => exact ⟨u,v,l,rfl⟩

private theorem select {R : V → V → Prop} {x u v : V} (h : R u x ∨ R v x) :
    ∃ w, (w = u ∨ w = v) ∧ R w x := by
  rcases h with h | h
  · exact ⟨u, .inl rfl, h⟩
  · exact ⟨v, .inr rfl, h⟩

private theorem common {R : V → V → Prop} {u v x y z : V} {l : List V}
    (hx : R u x ∨ R v x) (hy : R u y ∨ R v y) (hz : R u z ∨ R v z) :
    ∃ w, (w = u ∨ w = v) ∧ ∃ a b c,
      (a::b::c::l).Perm (x::y::z::l) ∧ R w a ∧ R w b := by
  have p : (x::z::y::l).Perm (x::y::z::l) := .cons x (.swap y z l)
  have q : (y::z::x::l).Perm (x::y::z::l) :=
    (.cons y (.swap x z l) : List.Perm _ _).trans (.swap x y _)
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · exact ⟨u,.inl rfl,x,y,z,.refl _,hx,hy⟩
    rcases hz with hz | hz
    · exact ⟨u,.inl rfl,x,z,y,p,hx,hz⟩
    · exact ⟨v,.inr rfl,y,z,x,q,hy,hz⟩
  · rcases hy with hy | hy
    · rcases hz with hz | hz
      · exact ⟨u,.inl rfl,y,z,x,q,hy,hz⟩
      · exact ⟨v,.inr rfl,x,z,y,p,hx,hz⟩
    · exact ⟨v,.inr rfl,x,y,z,.refl _,hx,hy⟩

private theorem picked {w u v : V} {s t : List V}
    (h : w = u ∨ w = v) (hs : s.Sublist t) :
    (w::s).Sublist (u::v::t) := by
  rcases h with rfl | rfl
  · exact .cons_cons _ (.cons _ hs)
  · exact .cons _ (.cons_cons _ hs)

/-- The path comparison only needs an ordered selection of internal vertices,
a list of distinct exterior vertices, and a rearrangement into a chain. -/
private def Bound (R : V → V → Prop) (X : Finset V) (a b : V) (t : List V) : Prop :=
  ∀ (s xs q : List V), s.Sublist t → xs.Nodup → (∀ x ∈ xs, x ∈ X) →
    q.Perm ((a :: (s ++ [b])) ++ xs) → q.IsChain R → q.length ≤ t.length + 2

/-- At each step a chain in the other color raises the lower bound on
the longest path, exposing another consecutive internal pair. The first
two pairs yield common neighbors of disjoint pairs of exterior vertices.
The last two pairs supply the leaves of the final eleven-vertex path. -/
private theorem extend {R : V → V → Prop} {X : Finset V} {a b : V} {t : List V}
    (sym : ∀ {x y}, R x y → R y x)
    (cap : t.length + 2 ≤ 10) (many : 5 ≤ X.card)
    (left : ∀ x ∈ X, R a x) (right : ∀ x ∈ X, R b x)
    (pairs : t.IsChain (fun u v => ∀ x ∈ X, R u x ∨ R v x))
    (test : Bound R X a b t) : False := by
  classical
  unfold Bound at test
  obtain ⟨x,y,z,r,s,nd,mem⟩ := five many
  have h4 := test [] [x,y] [x,a,y,b] (List.nil_sublist _)
    (List.Nodup.of_append_left (l₂ := [z,r,s]) nd)
    (fun u hu => mem u ((List.sublist_append_left [x,y] [z,r,s]).subset hu))
    (by
      apply List.perm_iff_count.mpr
      intro i
      simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]
      ac_rfl)
    (.cons_cons (sym (left x (mem x (by simp)))) (.cons_cons (left y (mem y (by simp)))
      (.cons_cons (sym (right y (mem y (by simp)))) (.singleton _))))
  change 4 ≤ _ at h4
  obtain ⟨u,v,t,rfl⟩ := peel (show 2 ≤ t.length by omega)
  have h := (List.isChain_cons_cons.mp pairs).1
  obtain ⟨p,hp,x₁,x₂,z₁,perm₁,h₁,h₂⟩ := common (l := [r,s])
    (h x (mem x (by simp))) (h y (mem y (by simp))) (h z (mem z (by simp)))
  have nd₁ : [x₁,x₂,z₁,r,s].Nodup := perm₁.nodup_iff.mpr nd
  have mem₁ : ∀ i ∈ [x₁,x₂,z₁,r,s], i ∈ X := fun i hi => mem i (perm₁.subset hi)
  have a₂ := sym (left x₂ (mem₁ x₂ (by simp)))
  have h6 := test [p] [x₁,x₂,z₁] [x₁,p,x₂,a,z₁,b] (picked hp (List.nil_sublist _))
    (List.Nodup.of_append_left (l₂ := [r,s]) nd₁)
    (fun i hi => mem₁ i ((List.sublist_append_left [x₁,x₂,z₁] [r,s]).subset hi))
    (by
      apply List.perm_iff_count.mpr
      intro i
      simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]
      ac_rfl)
    (.cons_cons (sym h₁) (.cons_cons h₂ (.cons_cons a₂
      (.cons_cons (left z₁ (mem₁ z₁ (by simp)))
        (.cons_cons (sym (right z₁ (mem₁ z₁ (by simp)))) (.singleton _))))))
  change 6 ≤ t.length + 2 + 2 at h6
  obtain ⟨u',v',t,rfl⟩ := peel (show 2 ≤ t.length by omega)
  have h' := (List.isChain_cons_cons.mp pairs.tail.tail).1
  obtain ⟨q,hq,x₃,x₄,x₅,perm₂,h₃,h₄⟩ := common (l := [])
    (h' z₁ (mem₁ z₁ (by simp))) (h' r (mem₁ r (by simp))) (h' s (mem₁ s (by simp)))
  have perm := (perm₂.cons x₂).cons x₁
  have nd₂ : [x₁,x₂,x₃,x₄,x₅].Nodup := perm.nodup_iff.mpr nd₁
  have mem₂ : ∀ i ∈ [x₁,x₂,x₃,x₄,x₅], i ∈ X := fun i hi => mem₁ i (perm.subset hi)
  have a₃ := left x₃ (mem₂ x₃ (by simp))
  have b₄ := sym (right x₄ (mem₂ x₄ (by simp)))
  have h8 := test [p,q] [x₁,x₂,x₃,x₄] [x₁,p,x₂,a,x₃,q,x₄,b]
    (picked hp (picked hq (List.nil_sublist _)))
    (List.Nodup.of_append_left (l₂ := [x₅]) nd₂)
    (fun i hi => mem₂ i ((List.sublist_append_left [x₁,x₂,x₃,x₄] [x₅]).subset hi))
    (by
      apply List.perm_iff_count.mpr
      intro i
      simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]
      ac_rfl)
    (.cons_cons (sym h₁) (.cons_cons h₂ (.cons_cons a₂ (.cons_cons a₃
      (.cons_cons (sym h₃) (.cons_cons h₄ (.cons_cons b₄ (.singleton _))))))))
  change 8 ≤ t.length + 4 + 2 at h8
  obtain ⟨u₃,v₃,t,rfl⟩ := peel (show 2 ≤ t.length by omega)
  have h'' := (List.isChain_cons_cons.mp pairs.tail.tail.tail.tail).1
  obtain ⟨w,hw,hw₅⟩ := select (h'' x₅ (mem₂ x₅ (by simp)))
  have b₅ := right x₅ (mem₂ x₅ (by simp))
  have ch : [x₁,p,x₂,a,x₃,q,x₄,b,x₅,w].IsChain R :=
    .cons_cons (sym h₁) (.cons_cons h₂ (.cons_cons a₂ (.cons_cons a₃
      (.cons_cons (sym h₃) (.cons_cons h₄ (.cons_cons b₄ (.cons_cons b₅
        (.cons_cons (sym hw₅) (.singleton _)))))))))
  have h10 := test [p,q,w] [x₁,x₂,x₃,x₄,x₅] [x₁,p,x₂,a,x₃,q,x₄,b,x₅,w]
    (picked hp (picked hq (picked hw (List.nil_sublist _)))) nd₂ mem₂
    (by
      apply List.perm_iff_count.mpr
      intro i
      simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]
      ac_rfl) ch
  change 10 ≤ t.length + 6 + 2 at h10
  obtain ⟨u₄,v₄,t,rfl⟩ := peel (show 2 ≤ t.length by omega)
  have hlast := (List.isChain_cons_cons.mp pairs.tail.tail.tail.tail.tail.tail).1
  obtain ⟨d,hd,hd₁⟩ := select (hlast x₁ (mem₂ x₁ (by simp)))
  have h11 := test [p,q,w,d] [x₁,x₂,x₃,x₄,x₅] [d,x₁,p,x₂,a,x₃,q,x₄,b,x₅,w]
    (picked hp (picked hq (picked hw (picked hd (List.nil_sublist _))))) nd₂ mem₂
    (by
      apply List.perm_iff_count.mpr
      intro i
      simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]
      ac_rfl) (.cons_cons hd₁ ch)
  change 11 ≤ t.length + 8 + 2 at h11
  change t.length + 8 + 2 ≤ 10 at cap
  omega

private structure Mono (c : V → V → Fin 3) (A : Finset V) (i : Fin 3) (p : List V) : Prop where
  inside : ∀ x ∈ p, x ∈ A
  nd : p.Nodup
  chain : p.IsChain (fun x y => c x y = i)

private structure Longest (c : V → V → Fin 3) (A : Finset V) (i : Fin 3) (p : List V)
    : Prop extends Mono c A i p where
  bound : ∀ j q, Mono c A j q → q.length ≤ p.length

private theorem ends {p : List V} (h : 2 ≤ p.length) : ∃ a t b, p = a :: (t ++ [b]) := by
  obtain ⟨a,p,rfl⟩ := List.exists_cons_of_ne_nil (show p ≠ [] by intro e; simp [e] at h)
  induction p using List.reverseRecOn with
  | nil => simp at h
  | append_singleton t b => exact ⟨a,t,b,rfl⟩

private theorem longest {c : V → V → Fin 3} (free : Free c) {A : Finset V}
    (hA : 15 ≤ A.card) :
    ∃ i a t b, Longest c A i (a :: (t ++ [b])) := by
  classical
  let lengths := (Finset.range 11).filter fun n => ∃ i p, Mono c A i p ∧ p.length = n
  have two : 2 ∈ lengths := by
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
    refine Finset.mem_filter.mpr ⟨by decide +kernel, c a b, [a,b], ?_, rfl⟩
    exact ⟨by simp [ha,hb], by simp [ne], List.isChain_pair.mpr rfl⟩
  obtain ⟨m,hm,maxi⟩ := Finset.exists_max_image lengths id ⟨2,two⟩
  obtain ⟨i,p,hp,rfl⟩ := (Finset.mem_filter.mp hm).2
  obtain ⟨a,t,b,rfl⟩ := ends (show 2 ≤ p.length from maxi 2 two)
  refine ⟨i,a,t,b,hp,?_⟩
  intro j q hq
  apply maxi q.length
  have le := free j q hq.nd hq.chain
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),j,q,hq,rfl⟩

variable {c : V → V → Fin 3} {A : Finset V} {i : Fin 3} {p : List V}

private theorem Longest.no_insert (h : Longest c A i p) {x : V} (hx : x ∈ A) (nx : x ∉ p)
    (s t : List V) (eqn : p = s ++ t)
    (ch : (s ++ x :: t).IsChain (fun u v => c u v = i)) : False := by
  subst p
  have nd := List.nodup_middle.mpr (List.Nodup.cons nx h.nd)
  have mem : ∀ u ∈ s ++ x :: t, u ∈ A := by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact h.inside u (List.mem_append.mpr (.inl hu))
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hx
    · exact h.inside u (List.mem_append.mpr (.inr hu))
  have le := h.bound i _ ⟨mem,nd,ch⟩
  simp at le

private theorem Longest.no_pair (h : Longest c A i p) {x : V} (hx : x ∈ A) (nx : x ∉ p)
    {u v : V} (edge : List.IsInfix [u,v] p) (hu : c u x = i) (hv : c x v = i) : False := by
  obtain ⟨s,t,e⟩ := edge
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e
  subst p
  obtain ⟨l,_,r⟩ := List.isChain_append_cons_cons.mp h.chain
  apply h.no_insert hx nx (s ++ [u]) (v :: t) (by simp)
  rw [List.append_assoc]
  exact List.isChain_append_cons_cons.mpr ⟨l,hu,.cons_cons hv r⟩

variable [DecidableEq V]

private theorem compare {a b : V} {t : List V}
    (h : Longest c A i (a :: (t ++ [b]))) (j : Fin 3) :
    Bound (fun u v => c u v = j) (A \ (a :: (t ++ [b])).toFinset) a b t := by
  intro s xs q hs hxs mxs perm chain
  have sub : (a :: (s ++ [b])).Sublist (a :: (t ++ [b])) :=
    .cons_cons _ (hs.append (.refl _))
  have nd : ((a :: (s ++ [b])) ++ xs).Nodup := by
    refine List.Nodup.append (h.nd.sublist sub) hxs ?_
    intro x hx hy
    exact (Finset.mem_sdiff.mp (mxs x hy)).2 (List.mem_toFinset.mpr (sub.subset hx))
  have mem : ∀ x ∈ q, x ∈ A := by
    intro x hx
    rcases List.mem_append.mp (perm.subset hx) with hx | hx
    · exact h.inside x (sub.subset hx)
    · exact (Finset.mem_sdiff.mp (mxs x hx)).1
  simpa using h.bound j q ⟨mem,perm.nodup_iff.mpr nd,chain⟩

end Clique
open Clique

/-- A complete host on at least fifteen vertices cannot omit one color. -/
theorem clique15 {V : Type} [DecidableEq V] (c : V → V → Fin 3)
    (sym : ∀ x y, c x y = c y x) (free : Free c) (k : Fin 3) (A : Finset V)
    (cl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c x y ≠ k) (hA : 15 ≤ A.card) : False := by
  obtain ⟨i,a,t,b,h⟩ := longest free hA
  let p := a :: (t ++ [b])
  let X := A \ p.toFinset
  have ik : i ≠ k := by
    have ne : t ++ [b] ≠ [] := by simp
    obtain ⟨u,l,e⟩ := List.exists_cons_of_ne_nil ne
    have m := h.toMono
    rw [e] at m
    have diff : a ≠ u := fun eqn => (List.nodup_cons.mp m.nd).1 (List.mem_cons.mpr (.inl eqn))
    rw [← (List.isChain_cons_cons.mp m.chain).1]
    exact cl a (m.inside a (by simp)) u (m.inside u (by simp)) diff
  obtain ⟨j,other⟩ := (show ∀ i k : Fin 3, i ≠ k → ∃ j : Fin 3,
    ∀ w : Fin 3, w ≠ k → w ≠ i → w = j by decide +kernel) i k ik
  have flip : ∀ u ∈ p, ∀ x ∈ X, c u x ≠ i → c u x = j := by
    intro u hu x hx
    obtain ⟨hx,nx⟩ := Finset.mem_sdiff.mp hx
    exact other _ (cl u (h.inside u hu) x hx (by
      intro e
      subst u
      exact nx (List.mem_toFinset.mpr hu)))
  have cap : p.length ≤ 10 := free i p h.nd h.chain
  have many : 5 ≤ X.card := by
    apply le_trans _ (Finset.le_card_sdiff p.toFinset A)
    rw [List.toFinset_card_of_nodup (show p.Nodup from h.nd)]
    omega
  refine extend (fun {x y} e => (sym y x).trans e)
    (by simpa only [p,List.length_cons,List.length_append,List.length_nil] using cap)
    many ?_ ?_ ?_ (Clique.compare h j)
  · intro x hx
    apply flip a (by simp [p]) x hx
    intro ax
    obtain ⟨hx,nx⟩ := Finset.mem_sdiff.mp hx
    exact h.no_insert hx (fun e => nx (List.mem_toFinset.mpr e)) [] p rfl
      (.cons_cons ((sym x a).trans ax) h.chain)
  · intro x hx
    apply flip b (by simp [p]) x hx
    intro bx
    obtain ⟨hx,nx⟩ := Finset.mem_sdiff.mp hx
    apply h.no_insert hx (fun e => nx (List.mem_toFinset.mpr e)) p [] (List.append_nil _).symm
    apply h.chain.append (.singleton _)
    rw [show a :: (t ++ [b]) = (a :: t) ++ [b] from rfl, List.getLast?_append]
    simp [bx]
  · have pairs : p.IsChain (fun u v => ∀ x ∈ X, c u x = j ∨ c v x = j) := by
      apply (List.isChain_isInfix p).imp_of_mem_imp
      intro u v hu hv edge x hx
      by_cases ux : c u x = i
      · right
        apply flip v hv x hx
        intro vx
        obtain ⟨hx,nx⟩ := Finset.mem_sdiff.mp hx
        exact h.no_pair hx (fun e => nx (List.mem_toFinset.mpr e)) edge ux ((sym x v).trans vx)
      · exact .inl (flip u hu x hx ux)
    exact (show (t ++ [b]).IsChain _ from pairs.tail).left_of_append

end P11
