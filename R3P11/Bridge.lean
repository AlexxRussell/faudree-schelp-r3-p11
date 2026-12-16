module

public import R3P11.RamseyDefs
public import R3P11.HostBase

@[expose] public section

open SimpleGraph

namespace P11

variable {V : Type}

theorem path_copy_iff (G : SimpleGraph V) :
    pathGraph 11 ⊑ G ↔ ∃ f : Fin 11 → V, Function.Injective f ∧
      ∀ i : Fin 10, G.Adj (f i.castSucc) (f i.succ) := by
  constructor
  · rintro ⟨g⟩
    exact ⟨g.toHom, g.injective, fun _ => g.toHom.map_rel' (pathGraph_adj.mpr (.inl rfl))⟩
  · rintro ⟨f, hi, h⟩
    have step {a b : Fin 11} (hab : a.val + 1 = b.val) : G.Adj (f a) (f b) := by
      let i : Fin 10 := ⟨a, by omega⟩
      have e : i.succ = b := Fin.ext hab
      rw [← e]
      exact h i
    refine ⟨⟨⟨f, ?_⟩, hi⟩⟩
    intro a b hab
    exact (pathGraph_adj.mp hab).elim step (fun h' => (step h').symm)

def graph (c : V → V → Fin 3) (sym : ∀ x y, c x y = c y x) (k : Fin 3) : SimpleGraph V where
  Adj x y := x ≠ y ∧ c x y = k
  symm := ⟨fun x y h => ⟨h.1.symm, (sym x y).symm.trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance graphDec (c : V → V → Fin 3) (sym : ∀ x y, c x y = c y x) (k : Fin 3)
    [DecidableEq V] : DecidableRel (graph c sym k).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ c x y = k))

theorem partition (c : V → V → Fin 3) (sym : ∀ x y, c x y = c y x) :
    R3P11.IsEdgeColouring (⊤ : SimpleGraph V) (graph c sym) := by
  constructor
  · ext x y
    rw [top_adj, iSup_adj]
    exact ⟨fun hn => ⟨_, hn, rfl⟩, fun ⟨_, h⟩ => h.ne⟩
  · intro i j hij
    exact SimpleGraph.disjoint_left.mpr fun _ _ h g => hij (h.2.symm.trans g.2)

theorem read_partition (G : Fin 3 → SimpleGraph V) (h : R3P11.IsEdgeColouring (⊤ : SimpleGraph V) G) :
    ∃ c : V → V → Fin 3, ∃ sym : ∀ x y, c x y = c y x, G = graph c sym := by
  classical
  have he : ∀ x y, ∃ k, (x = y → k = 0) ∧ (x ≠ y → (G k).Adj x y) := by
    intro x y
    by_cases e : x = y
    · exact ⟨0, fun _ => rfl, fun ne => (ne e).elim⟩
    · have g : (⊤ : SimpleGraph V).Adj x y := e
      rw [h.1, iSup_adj] at g
      obtain ⟨k,hk⟩ := g
      exact ⟨k, fun eq => (e eq).elim, fun _ => hk⟩
  choose c hc using he
  have val {x y : V} {k : Fin 3} (a : (G k).Adj x y) : c x y = k := by
    by_contra ne
    exact SimpleGraph.disjoint_left.mp (h.2 _ _ ne) x y ((hc x y).2 a.ne) a
  have sym : ∀ x y, c x y = c y x := by
    intro x y
    by_cases eq : x = y
    · rw [eq]
    · exact val ((hc y x).2 (Ne.symm eq)).symm
  refine ⟨c, sym, ?_⟩
  funext k
  ext x y
  change (G k).Adj x y ↔ x ≠ y ∧ c x y = k
  exact ⟨fun a => ⟨a.ne, val a⟩, fun ⟨ne,e⟩ => e ▸ (hc x y).2 ne⟩

theorem raw_iff (c : V → V → Fin 3) (sym : ∀ x y, c x y = c y x) :
    (∃ k, pathGraph 11 ⊑ graph c sym k) ↔
    ∃ k : Fin 3, ∃ f : Fin 11 → V, Function.Injective f ∧
      ∀ i : Fin 10, c (f i.castSucc) (f i.succ) = k := by
  simp_rw [path_copy_iff]
  exact ⟨fun ⟨k, f, hi, h⟩ => ⟨k, f, hi, fun i => (h i).2⟩,
    fun ⟨k, f, hi, h⟩ => ⟨k, f, hi, fun i => ⟨hi.ne Fin.castSucc_lt_succ.ne, h i⟩⟩⟩

theorem free_iff (c : V → V → Fin 3) :
    Free c ↔ ¬ ∃ k : Fin 3, ∃ f : Fin 11 → V, Function.Injective f ∧
      ∀ i : Fin 10, c (f i.castSucc) (f i.succ) = k := by
  constructor
  · rintro h ⟨k, f, hi, hp⟩
    have hc : (List.ofFn f).IsChain (fun x y => c x y = k) := by
      rw [List.isChain_iff_getElem]
      intro i a
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact hp ⟨i, by simp at a; omega⟩
    simpa using h k _ (List.nodup_ofFn.mpr hi) hc
  · intro h k p hd hp
    by_contra! hn
    apply h
    refine ⟨k, fun i => p[i.val]'(by omega), ?_, ?_⟩
    · exact fun a b he => Fin.ext (hd.getElem_inj_iff.mp he)
    · exact fun i => List.isChain_iff_getElem.mp hp i.val (by omega)

end P11
