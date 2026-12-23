def Hoare {T : Type} (pre post : T → Prop) (run : T → T) : Prop :=
  ∀ t, pre t → post (run t)

def Nash {A B S : Type} (outcome : A → B → S)
    (uA uB : S → Nat) (a0 : A) (b0 : B) : Prop :=
  (∀ a, uA (outcome a b0) ≤ uA (outcome a0 b0)) ∧
  (∀ b, uB (outcome a0 b) ≤ uB (outcome a0 b0))

theorem verified_refinement_preserves_nash
    {A B S T : Type}
    (spec : A → B → S) (impl : A → B → T) (run : T → T)
    (uA uB : S → Nat) (vA vB : T → Nat)
    (rel : S → T → Prop) (pre post : T → Prop)
    (a0 : A) (b0 : B)
    (hrel : ∀ a b, rel (spec a b) (run (impl a b)))
    (hA : ∀ s t, rel s t → uA s = vA t)
    (hB : ∀ s t, rel s t → uB s = vB t)
    (hNash : Nash spec uA uB a0 b0)
    (hHoare : Hoare pre post run)
    (hPre : pre (impl a0 b0)) :
    Nash (fun a b => run (impl a b)) vA vB a0 b0 ∧
      post (run (impl a0 b0)) := by
  constructor
  · constructor
    · intro a
      calc
        vA (run (impl a b0)) = uA (spec a b0) :=
          (hA _ _ (hrel a b0)).symm
        _ ≤ uA (spec a0 b0) := hNash.1 a
        _ = vA (run (impl a0 b0)) := hA _ _ (hrel a0 b0)
    · intro b
      calc
        vB (run (impl a0 b)) = uB (spec a0 b) :=
          (hB _ _ (hrel a0 b)).symm
        _ ≤ uB (spec a0 b0) := hNash.2 b
        _ = vB (run (impl a0 b0)) := hB _ _ (hrel a0 b0)
  · exact hHoare (impl a0 b0) hPre