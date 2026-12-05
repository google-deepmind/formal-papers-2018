module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Supantha Pandit, "Covering
   and Packing of Rectilinear Subdivision", arXiv:1809.07214, https://arxiv.org/abs/1809.07214.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_07214.RP3SATGadgets

/-!
# Satisfiability Soundness and Completeness of `compileOps`

Proves that the constant-stride macro-step compiler `compileOps` preserves satisfiability under
cyclic wire propagation (`compileOps_sat_sound` and `compileOps_sat_complete`).
-/

public section

namespace Papers.arxiv_1809_07214

/-! ### 7. Satisfiability Equivalence of `compileOps` -/

/-- Effect of a single macro-step on the wire permutation `π : ℕ → ℕ`. -/
@[expose] def applyOp (op : RP3Op) (π : ℕ → ℕ) : ℕ → ℕ :=
  if opIsEval op then π
  else fun j =>
    let k := opSwapIdx op
    if j = k then π (k + 1) else if j = k + 1 then π k else π j

/-- Running permutation after executing a list of macro-steps. -/
@[expose] def applyOps : List RP3Op → (ℕ → ℕ) → (ℕ → ℕ)
  | [], π => π
  | op :: rest, π => applyOps rest (applyOp op π)

@[simp] lemma applyOps_nil (π : ℕ → ℕ) : applyOps [] π = π := rfl
@[simp] lemma applyOps_cons (op : RP3Op) (rest : List RP3Op) (π : ℕ → ℕ) :
    applyOps (op :: rest) π = applyOps rest (applyOp op π) := rfl

lemma applyOp_of_isEval {op : RP3Op} (h : opIsEval op = true) (π : ℕ → ℕ) :
    applyOp op π = π := by
  simp [applyOp, h]

@[simp] lemma applyOp_mkEvalOp (pa pb pc : Bool) (π : ℕ → ℕ) :
    applyOp (mkEvalOp pa pb pc) π = π := rfl

lemma applyOp_mkSwapOp (k : ℕ) (π : ℕ → ℕ) (j : ℕ) :
    applyOp (mkSwapOp k) π j = if j = k then π (k + 1) else if j = k + 1 then π k else π j :=
  rfl

lemma applyOps_append (l1 l2 : List RP3Op) (π : ℕ → ℕ) :
    applyOps (l1 ++ l2) π = applyOps l2 (applyOps l1 π) := by
  induction l1 generalizing π with
  | nil => rfl
  | cons op rest ih => simp [applyOps, ih]

lemma applyOp_swap_invol (k : ℕ) (π : ℕ → ℕ) :
    applyOp (mkSwapOp k) (applyOp (mkSwapOp k) π) = π := by
  funext j
  simp only [applyOp_mkSwapOp]
  by_cases h1 : j = k
  · subst h1; simp
  · by_cases h2 : j = k + 1
    · subst h2; simp
    · simp [h1, h2]

lemma applyOps_swaps_reverse (ks : List ℕ) (π : ℕ → ℕ) :
    applyOps (ks.map mkSwapOp ++ (ks.map mkSwapOp).reverse) π = π := by
  induction ks generalizing π with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.map_cons, List.reverse_cons, List.cons_append, applyOps_append, applyOps]
    rw [← applyOps_append, ih, applyOp_swap_invol]

lemma applyOps_bijective (l : List RP3Op) : Function.Bijective (applyOps l id) := by
  induction l using List.reverseRecOn with
  | nil => exact Function.bijective_id
  | append_singleton l op ih =>
    simp only [applyOps_append, applyOps]
    have hinv : Function.Involutive (fun x =>
        if opIsEval op then x
        else let k := opSwapIdx op
          if x = k then k + 1 else if x = k + 1 then k else x) := by
      intro x; cases opIsEval op <;> simp only [↓reduceIte, Bool.false_eq_true]
      split_ifs <;> omega
    have heq_comp : applyOp op (applyOps l id) =
        (applyOps l id) ∘ (fun x =>
          if opIsEval op then x
          else let k := opSwapIdx op
            if x = k then k + 1 else if x = k + 1 then k else x) := by
      funext x; unfold applyOp; cases opIsEval op <;>
        simp only [↓reduceIte, Bool.false_eq_true, Function.comp_apply]
      split_ifs <;> rfl
    rw [heq_comp]
    exact ih.comp hinv.bijective

private lemma applyOps_surj {n : ℕ} (l : List RP3Op) (hl : ∀ op ∈ l, opValid n op) :
    ∀ i < n, ∃ j < n, applyOps l id j = i := by
  induction l using List.reverseRecOn with
  | nil => intro i hi; exact ⟨i, hi, rfl⟩
  | append_singleton l op ih =>
    intro i hi
    simp only [applyOps_append, applyOps]
    obtain ⟨j, hj, hjeq⟩ := ih (fun x hx => hl x (by simp [hx])) i hi
    have hop_v := hl op (by simp)
    cases h : opIsEval op
    · have hk := hop_v.resolve_left (by simp [h])
      by_cases h1 : j = opSwapIdx op
      · refine ⟨opSwapIdx op + 1, by omega, ?_⟩
        unfold applyOp; simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.add_eq_left]
        exact h1 ▸ hjeq
      · by_cases h2 : j = opSwapIdx op + 1
        · refine ⟨opSwapIdx op, by omega, ?_⟩
          unfold applyOp; simp only [h, Bool.false_eq_true, ↓reduceIte]
          exact h2 ▸ hjeq
        · refine ⟨j, hj, ?_⟩
          unfold applyOp; simp [h, h1, h2, hjeq]
    · exact ⟨j, hj, by unfold applyOp; simp [h, hjeq]⟩

private lemma applyOps_lt {n : ℕ} (l : List RP3Op) (hl : ∀ op ∈ l, opValid n op) :
    ∀ j < n, applyOps l id j < n := by
  induction l using List.reverseRecOn with
  | nil => intro j hj; exact hj
  | append_singleton l op ih =>
    intro j hj
    simp only [applyOps_append, applyOps]
    have hop_v := hl op (by simp)
    have hih := ih fun x hx => hl x (by simp [hx])
    unfold applyOp
    cases h : opIsEval op
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hk := hop_v.resolve_left (by simp [h])
      split_ifs
      · exact hih _ (by omega)
      · exact hih _ (by omega)
      · exact hih _ hj
    · simp only [↓reduceIte]; exact hih _ hj

lemma compileOps_sat_sound {n : ℕ} {ops : List RP3Op} (hn : 3 ≤ n) (hne : ops ≠ [])
    (hops : ∀ op ∈ ops, opValid n op) (hret : applyOps ops id = id)
    (hsat : IsSatisfiableRP3SAT (compileOps n ops)) :
    ∃ α : ℕ → Bool, ∀ (s : ℕ) (hs : s < ops.length),
      let op := ops[s]'hs
      let π := applyOps (ops.take s) id
      opIsEval op = true →
      ((α (π 0) == opPa op) || (α (π 1) == opPb op) || (α (π 2) == opPc op)) = true := by
  obtain ⟨σ, hσ⟩ := hsat
  let S := ops.length
  have hS : 1 ≤ S := List.length_pos_of_ne_nil hne
  let op0 := ops.headD (mkEvalOp false false false)
  have hop0_eq : op0 = ops[0]'(by omega) := by
    cases ops with
    | nil => exact (hne rfl).elim
    | cons a _ => rfl
  have hmem_int : ∀ (s : ℕ) (hs : s < S) c,
      c ∈ stepInternalClauses n s (ops[s]'hs) → c.eval σ = true := by
    intro s hs c hc
    apply hσ c
    simp only [compileOps_clauses_eq, List.mem_append]
    left; left; left
    refine List.mem_flatMap.mpr ⟨(ops[s]'hs, s), ?_, hc⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_eq_getElem hs]
  have hodd_ft : ∀ (s : ℕ) (hs : s < S) (j : ℕ) (hj : j < n), σ (oddFTVar n s j) = false := by
    intro s hs j hj
    apply eval_forceFalse_sound
    intro c hc
    apply hmem_int s hs c
    rw [stepInternalClauses_eq]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
      List.mem_append_left _ hc⟩)
  have hodd_fb : ∀ (s : ℕ) (hs : s < S) (j : ℕ) (hj : j < n), σ (oddFBVar n s j) = false := by
    intro s hs j hj
    apply eval_forceFalse_sound
    intro c hc
    apply hmem_int s hs c
    rw [stepInternalClauses_eq]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
      List.mem_append_right _ hc⟩)
  have htop_imp : ∀ (s : ℕ) (hs : s < S) (j : ℕ) (hj : j < n),
      σ (evenTopVar n s (ops[s]'hs) j) = true → σ (oddWireVar n s (n - 1 - j)) = true := by
    intro s hs j hj hval
    have hk : n - 1 - j < n := by omega
    have hcl : (⟨evenTopVar n s (ops[s]'hs) (n - 1 - (n - 1 - j)), oddFTVar n s (n - 1 - j),
        oddWireVar n s (n - 1 - j), false, true, true, true, 20 + (n - 1 - j)⟩ :
        RP3SATClause).eval σ = true := by
      apply hσ
      simp only [compileOps_clauses_eq, List.mem_append]
      left; left; right
      refine List.mem_flatMap.mpr ⟨(ops[s]'hs, s), ?_, List.mem_map.mpr
        ⟨n - 1 - j, List.mem_range.mpr hk, rfl⟩⟩
      rw [List.mem_zipIdx_iff_getElem?]
      simp [List.getElem?_eq_getElem hs]
    have hsub : n - 1 - (n - 1 - j) = j := by omega
    rw [hsub] at hcl
    simp only [RP3SATClause.eval_eq, hval, hodd_ft s hs (n - 1 - j) hk] at hcl
    simpa using hcl
  have hbot_imp : ∀ (s : ℕ) (hs : s + 1 < S) (j : ℕ) (hj : j < n),
      σ (oddWireVar n s (n - 1 - j)) = true →
      σ (evenBotVar n (s + 1) (ops[s + 1]'hs) j) = true := by
    intro s hs j hj hval
    have hcl : (⟨oddWireVar n s (n - 1 - j), oddFBVar n s (n - 1 - j),
        evenBotVar n (s + 1) (ops[s + 1]'hs) j, false, true, true, false, 20 + j⟩ :
        RP3SATClause).eval σ = true := by
      apply hσ
      simp only [compileOps_clauses_eq, List.mem_append]
      left; right
      refine List.mem_flatMap.mpr ⟨(ops[s + 1]'hs, s), ?_, List.mem_map.mpr
        ⟨j, List.mem_range.mpr hj, rfl⟩⟩
      rw [List.mem_zipIdx_iff_getElem?]
      have hs' : s < (ops.drop 1).length := by rw [List.length_drop]; omega
      simp only [List.getElem?_eq_getElem hs', List.getElem_drop, Option.some.injEq]
      congr 1; omega
    simp only [RP3SATClause.eval_eq, hval, hodd_fb s (by omega) (n - 1 - j) (by omega)] at hcl
    simpa using hcl
  have hclose_imp : ∀ (j : ℕ) (hj : j < n),
      σ (oddWireVar n (S - 1) (n - 1 - j)) = true →
        σ (evenBotVar n 0 (ops[0]'(by omega)) j) = true := by
    intro j hj hval
    have hk : n - 1 - j < n := by omega
    have hcl : (⟨evenBotVar n 0 op0 (n - 1 - (n - 1 - j)), oddFTVar n (S - 1) (n - 1 - j),
        oddWireVar n (S - 1) (n - 1 - j), true, true, false, false, 20 + n + (n - 1 - j)⟩ :
        RP3SATClause).eval σ = true := by
      apply hσ
      simp only [compileOps_clauses_eq, List.mem_append]
      right
      exact List.mem_map.mpr ⟨n - 1 - j, List.mem_range.mpr hk, rfl⟩
    have hsub : n - 1 - (n - 1 - j) = j := by omega
    rw [hsub, hop0_eq] at hcl
    simp only [RP3SATClause.eval_eq, hval, hodd_ft (S - 1) (by omega) (n - 1 - j) hk] at hcl
    simpa using hcl
  have heven_eq : ∀ (s : ℕ) (hs : s < S) (j : ℕ) (hj : j < n),
      σ (evenTopVar n s (ops[s]'hs) j) =
        σ (evenBotVar n s (ops[s]'hs)
          (if opIsEval (ops[s]'hs) then j
           else let k := opSwapIdx (ops[s]'hs)
             if j = k then k + 1 else if j = k + 1 then k else j)) := by
    intro s hs j hj
    cases he : opIsEval (ops[s]'hs)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcr : σ (stepBase n s + opSwapIdx (ops[s]'hs) + 10) =
            σ (stepBase n s + opSwapIdx (ops[s]'hs) + 34) ∧
          σ (stepBase n s + opSwapIdx (ops[s]'hs) + 0) =
            σ (stepBase n s + opSwapIdx (ops[s]'hs) + 48) := by
        apply crossoverClauses_sound
        intro c hc
        apply hmem_int s hs c
        rw [stepInternalClauses_eq]
        exact List.mem_append_left _ (by simp [he, hc])
      rw [evenTopVar_eq, evenBotVar_eq]
      simp only [he, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : j = opSwapIdx (ops[s]'hs)
      · subst h1
        have hlt2 : ¬(opSwapIdx (ops[s]'hs) + 1 < opSwapIdx (ops[s]'hs)) := by omega
        simp only [lt_irrefl, hlt2, ↓reduceIte, Nat.add_eq_left]
        exact hcr.2
      · by_cases h2 : j = opSwapIdx (ops[s]'hs) + 1
        · subst h2
          have hlt : ¬(opSwapIdx (ops[s]'hs) + 1 < opSwapIdx (ops[s]'hs)) := by omega
          have hne : opSwapIdx (ops[s]'hs) + 1 ≠ opSwapIdx (ops[s]'hs) := by omega
          simp only [hlt, hne, lt_irrefl, ↓reduceIte]
          exact hcr.1.symm
        · by_cases h3 : j < opSwapIdx (ops[s]'hs)
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
    · simp only [↓reduceIte]
      have heb := evalBoxClauses_sound (base := stepBase n s) (pa := opPa (ops[s]'hs))
        (pb := opPb (ops[s]'hs)) (pc := opPc (ops[s]'hs)) (σ := σ) fun c hc => by
          apply hmem_int s hs c
          rw [stepInternalClauses_eq]
          exact List.mem_append_left _ (by simp [he, hc])
      rw [evenTopVar_eq, evenBotVar_eq]
      simp only [he, ↓reduceIte]
      split_ifs <;> first | rfl | exact heb.1
  have hperm_step : ∀ (s : ℕ) (hs : s < S) (j : ℕ) (hj : j < n),
      let π := applyOps (ops.take s) id
      let π' := applyOps (ops.take (s + 1)) id
      σ (evenBotVar n s (ops[s]'hs) j) = true →
      ∀ j' < n, π' j' = π j →
        σ (oddWireVar n s (n - 1 - j')) = true := by
    intro s hs j hj π π' hval j' hj' hπeq
    have htake : ops.take (s + 1) = ops.take s ++ [ops[s]'hs] := List.take_succ_eq_append_getElem hs
    have hπ'_def : π' = applyOp (ops[s]'hs) π := by
      simp only [π', π, htake, applyOps_append, applyOps]
    have hinj := (applyOps_bijective (ops.take s)).1
    have hidx : (if opIsEval (ops[s]'hs) then j'
        else let k := opSwapIdx (ops[s]'hs)
          if j' = k then k + 1 else if j' = k + 1 then k else j') = j := by
      apply hinj
      change _ = π j
      rw [← hπeq, hπ'_def]
      unfold applyOp
      cases opIsEval (ops[s]'hs)
      · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
      · simp only [↓reduceIte]; rfl
    apply htop_imp s hs j' hj'
    rw [heven_eq s hs j' hj', hidx]
    exact hval
  have hchain : ∀ (s t : ℕ) (ht : t < S) (hs : s ≤ t) (i : ℕ) (hi : i < n),
      ∀ (js : ℕ) (hjs : js < n), applyOps (ops.take s) id js = i →
      ∀ (jt : ℕ) (hjt : jt < n), applyOps (ops.take t) id jt = i →
      σ (evenBotVar n s (ops[s]'(by omega)) js) = true →
      σ (evenBotVar n t (ops[t]'ht) jt) = true := by
    intro s t
    induction t with
    | zero =>
      intro ht hs i _ js _ hjs jt _ hjt hval
      have hs0 : s = 0 := by omega
      subst hs0
      simp only [List.take_zero, applyOps, id_eq] at hjs hjt
      subst hjs; subst hjt; exact hval
    | succ t ih =>
      intro ht hs i hi js hjs hjs_eq jt hjt hjt_eq hval
      by_cases heq : s = t + 1
      · subst heq
        have hjeq : js = jt := (applyOps_bijective (ops.take (t + 1))).1 (hjs_eq.trans hjt_eq.symm)
        subst hjeq; exact hval
      · obtain ⟨jmid, hjmid, hmid_eq⟩ := applyOps_surj (ops.take t)
          (fun x hx => hops x (List.mem_of_mem_take hx)) i hi
        have hmid := ih (by omega) (by omega) i hi js hjs hjs_eq jmid hjmid hmid_eq hval
        have hodd := hperm_step t (by omega) jmid hjmid hmid jt hjt (hjt_eq.trans hmid_eq.symm)
        exact hbot_imp t ht jt hjt hodd
  let α : ℕ → Bool := fun i => σ (evenBotVar n 0 (ops[0]'(by omega)) i)
  have hwire_eq : ∀ (s : ℕ) (hs : s < S) (j : ℕ) (hj : j < n),
      σ (evenBotVar n s (ops[s]'hs) j) = α (applyOps (ops.take s) id j) := by
    intro s hs j hj
    set i := applyOps (ops.take s) id j
    have hi : i < n := applyOps_lt (ops.take s) (fun x hx => hops x (List.mem_of_mem_take hx)) j hj
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hval
      obtain ⟨jlast, hjlast, hlast_eq⟩ := applyOps_surj (ops.take (S - 1))
        (fun x hx => hops x (List.mem_of_mem_take hx)) i hi
      have hlast := hchain s (S - 1) (by omega) (by omega) i hi j hj rfl jlast hjlast hlast_eq hval
      have htakeS : ops.take (S - 1 + 1) = ops := by
        rw [show S - 1 + 1 = ops.length by omega, List.take_length]
      have hret_i : applyOps (ops.take (S - 1 + 1)) id i = i := by rw [htakeS, hret]; rfl
      have hodd := hperm_step (S - 1) (by omega) jlast hjlast hlast i hi
        (hret_i.trans hlast_eq.symm)
      exact hclose_imp i hi hodd
    · intro hval
      exact hchain 0 s hs (Nat.zero_le s) i hi i hi (by simp) j hj rfl hval
  refine ⟨α, fun s hs hev => ?_⟩
  have heb := evalBoxClauses_sound (base := stepBase n s) (pa := opPa (ops[s]'hs))
    (pb := opPb (ops[s]'hs)) (pc := opPc (ops[s]'hs)) (σ := σ) fun c hc => by
      apply hmem_int s hs c
      rw [stepInternalClauses_eq]
      exact List.mem_append_left _ (by simp [hev, hc])
  have h0 : σ (stepBase n s + 0) = α (applyOps (ops.take s) id 0) := by
    have := hwire_eq s hs 0 (by omega)
    simp only [evenBotVar_eq, hev, ↓reduceIte] at this; exact this
  have h1 : σ (stepBase n s + 54) = α (applyOps (ops.take s) id 1) := by
    have := hwire_eq s hs 1 (by omega)
    simp only [evenBotVar_eq, hev, ↓reduceIte] at this; exact this
  have h2 : σ (stepBase n s + 59) = α (applyOps (ops.take s) id 2) := by
    have := hwire_eq s hs 2 (by omega)
    simp only [evenBotVar_eq, hev, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at this
    exact this
  rw [← h0, ← h1, ← h2]
  exact heb.2

lemma compileOps_sat_complete {n : ℕ} {ops : List RP3Op} (hn : 3 ≤ n) (hne : ops ≠ [])
    (hops : ∀ op ∈ ops, opValid n op) (hret : applyOps ops id = id) {α : ℕ → Bool}
    (hα : ∀ (s : ℕ) (hs : s < ops.length),
      let op := ops[s]'hs
      let π := applyOps (ops.take s) id
      opIsEval op = true →
      ((α (π 0) == opPa op) || (α (π 1) == opPb op) || (α (π 2) == opPc op)) = true) :
    IsSatisfiableRP3SAT (compileOps n ops) := by
  let S := ops.length
  have hS : 1 ≤ S := List.length_pos_of_ne_nil hne
  have hstr_pos : 0 < stepStride n := by rw [stepStride_eq]; omega
  let σ : ℕ → Bool := fun v =>
    let s := v / stepStride n
    let off := v % stepStride n
    if hs : s < S then
      let op := ops[s]'hs
      let π := applyOps (ops.take s) id
      let π' := applyOps (ops.take (s + 1)) id
      if off < 60 + n then
        if opIsEval op then
          if off < 60 then evalBoxWitness (opPa op) (opPb op) (α (π 0)) (α (π 1)) (α (π 2)) off
          else α (π (off - 60 + 3))
        else
          let k := opSwapIdx op
          if off < k then α (π off)
          else if off < k + 49 then crossoverWitness (α (π k)) (α (π (k + 1))) (off - k)
          else α (π (off - 47))
      else
        let r := off - (60 + n)
        if r % 9 = 4 then α (π' (n - 1 - r / 9)) else false
    else false
  have hdiv : ∀ (s off : ℕ), off < stepStride n →
      (stepBase n s + off) / stepStride n = s ∧ (stepBase n s + off) % stepStride n = off := by
    intro s off hoff
    rw [stepBase_eq]
    rw [Nat.mul_comm s, Nat.mul_add_div hstr_pos, Nat.div_eq_of_lt hoff, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
    exact ⟨rfl, rfl⟩
  have hσ_bot : ∀ (s : ℕ) (hs : s < S) (j : ℕ) (hj : j < n),
      σ (evenBotVar n s (ops[s]'hs) j) = α (applyOps (ops.take s) id j) := by
    intro s hs j hj
    have hlt := evenBotVar_lt n s (ops[s]'hs) hn (hops _ (List.getElem_mem hs)) hj
    let off := evenBotVar n s (ops[s]'hs) j - stepBase n s
    have hoff_eq : evenBotVar n s (ops[s]'hs) j = stepBase n s + off := by omega
    have hoff_lt : off < stepStride n := by rw [stepStride_eq]; omega
    obtain ⟨hd, hm⟩ := hdiv s off hoff_lt
    rw [hoff_eq]
    dsimp only [σ]
    have hlt60 : off < 60 + n := by omega
    simp only [hd, hm, hs, hlt60, ↓reduceDIte, ↓reduceIte]
    cases he : opIsEval (ops[s]'hs)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hk := (hops _ (List.getElem_mem hs)).resolve_left (by simp [he])
      have hoff_val : off = if j < opSwapIdx (ops[s]'hs) then j
          else if j = opSwapIdx (ops[s]'hs) then opSwapIdx (ops[s]'hs) + 10
          else if j = opSwapIdx (ops[s]'hs) + 1 then opSwapIdx (ops[s]'hs) + 48
          else 47 + j := by
        dsimp only [off]; rw [evenBotVar_eq]; simp only [he, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
      simp only [hoff_val]
      by_cases h1 : j < opSwapIdx (ops[s]'hs)
      · simp [h1]
      · by_cases h2 : j = opSwapIdx (ops[s]'hs)
        · subst h2
          have ha : ¬(opSwapIdx (ops[s]'hs) + 10 < opSwapIdx (ops[s]'hs)) := by omega
          have hb : opSwapIdx (ops[s]'hs) + 10 < opSwapIdx (ops[s]'hs) + 49 := by omega
          have hc : opSwapIdx (ops[s]'hs) + 10 - opSwapIdx (ops[s]'hs) = 10 := by omega
          simp [ha, hb, hc]
        · by_cases h3 : j = opSwapIdx (ops[s]'hs) + 1
          · subst h3
            have ha : ¬(opSwapIdx (ops[s]'hs) + 48 < opSwapIdx (ops[s]'hs)) := by omega
            have hb : opSwapIdx (ops[s]'hs) + 48 < opSwapIdx (ops[s]'hs) + 49 := by omega
            have hc : opSwapIdx (ops[s]'hs) + 48 - opSwapIdx (ops[s]'hs) = 48 := by omega
            simp [h1, ha, hb, hc]
          · have ha : ¬(47 + j < opSwapIdx (ops[s]'hs)) := by omega
            have hb : ¬(47 + j < opSwapIdx (ops[s]'hs) + 49) := by omega
            have hc : 47 + j - 47 = j := by omega
            simp [h1, h2, h3, ha, hb, hc]
    · simp only [↓reduceIte]
      have hoff_val : off = if j = 0 then 0 else if j = 1 then 54 else if j = 2 then 59
          else 60 + (j - 3) := by
        dsimp only [off]; rw [evenBotVar_eq]; simp only [he, ↓reduceIte]; split_ifs <;> omega
      simp only [hoff_val]
      by_cases h0 : j = 0
      · subst h0; simp
      · by_cases h1 : j = 1
        · subst h1; simp
        · by_cases h2 : j = 2
          · subst h2; simp
          · have ha : ¬(60 + (j - 3) < 60) := by omega
            simp [h0, h1, h2, ha]
            congr 1; congr 1; omega
  have hσ_top : ∀ (s : ℕ) (hs : s < S) (j : ℕ) (hj : j < n),
      σ (evenTopVar n s (ops[s]'hs) j) = α (applyOps (ops.take (s + 1)) id j) := by
    intro s hs j hj
    have htake : ops.take (s + 1) = ops.take s ++ [ops[s]'hs] := List.take_succ_eq_append_getElem hs
    have hπ' : applyOps (ops.take (s + 1)) id j =
        applyOp (ops[s]'hs) (applyOps (ops.take s) id) j := by
      rw [htake, applyOps_append, applyOps, applyOps]
    rw [hπ']
    have hlt := evenTopVar_lt n s (ops[s]'hs) hn (hops _ (List.getElem_mem hs)) hj
    let off := evenTopVar n s (ops[s]'hs) j - stepBase n s
    have hoff_eq : evenTopVar n s (ops[s]'hs) j = stepBase n s + off := by omega
    have hoff_lt : off < stepStride n := by rw [stepStride_eq]; omega
    obtain ⟨hd, hm⟩ := hdiv s off hoff_lt
    rw [hoff_eq]
    dsimp only [σ]
    have hlt60 : off < 60 + n := by omega
    simp only [hd, hm, hs, hlt60, ↓reduceDIte, ↓reduceIte]
    unfold applyOp
    cases he : opIsEval (ops[s]'hs)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hk := (hops _ (List.getElem_mem hs)).resolve_left (by simp [he])
      have hoff_val : off = if j < opSwapIdx (ops[s]'hs) then j
          else if j = opSwapIdx (ops[s]'hs) then opSwapIdx (ops[s]'hs) + 0
          else if j = opSwapIdx (ops[s]'hs) + 1 then opSwapIdx (ops[s]'hs) + 34
          else 47 + j := by
        dsimp only [off]; rw [evenTopVar_eq]; simp only [he, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
      simp only [hoff_val]
      by_cases h1 : j < opSwapIdx (ops[s]'hs)
      · have hne1 : j ≠ opSwapIdx (ops[s]'hs) := by omega
        have hne2 : j ≠ opSwapIdx (ops[s]'hs) + 1 := by omega
        simp [h1, hne1, hne2]
      · by_cases h2 : j = opSwapIdx (ops[s]'hs)
        · subst h2
          simp
        · by_cases h3 : j = opSwapIdx (ops[s]'hs) + 1
          · subst h3
            have ha : ¬(opSwapIdx (ops[s]'hs) + 34 < opSwapIdx (ops[s]'hs)) := by omega
            have hb : opSwapIdx (ops[s]'hs) + 34 < opSwapIdx (ops[s]'hs) + 49 := by omega
            have hc : opSwapIdx (ops[s]'hs) + 34 - opSwapIdx (ops[s]'hs) = 34 := by omega
            simp [h1, ha, hb, hc]
          · have ha : ¬(47 + j < opSwapIdx (ops[s]'hs)) := by omega
            have hb : ¬(47 + j < opSwapIdx (ops[s]'hs) + 49) := by omega
            have hc : 47 + j - 47 = j := by omega
            simp [h1, h2, h3, ha, hb, hc]
    · simp only [↓reduceIte]
      have hoff_val : off = if j = 0 then 0 else if j = 1 then 6 else if j = 2 then 59
          else 60 + (j - 3) := by
        dsimp only [off]; rw [evenTopVar_eq]; simp only [he, ↓reduceIte]; split_ifs <;> omega
      simp only [hoff_val]
      by_cases h0 : j = 0
      · subst h0; simp
      · by_cases h1 : j = 1
        · subst h1; simp
        · by_cases h2 : j = 2
          · subst h2; simp
          · have ha : ¬(60 + (j - 3) < 60) := by omega
            simp [h0, h1, h2, ha]
            congr 1; congr 1; omega
  have hσ_oddWire : ∀ (s : ℕ) (hs : s < S) (k : ℕ) (hk : k < n),
      σ (oddWireVar n s k) = α (applyOps (ops.take (s + 1)) id (n - 1 - k)) := by
    intro s hs k hk
    have heq : oddWireVar n s k = stepBase n s + (60 + n + 9 * k + 4) := by
      rw [oddWireVar_eq]; omega
    have hlt : 60 + n + 9 * k + 4 < stepStride n := by rw [stepStride_eq]; omega
    obtain ⟨hd, hm⟩ := hdiv s _ hlt
    rw [heq]; dsimp only [σ]
    have hnot : ¬(60 + n + 9 * k + 4 < 60 + n) := by omega
    have hr : 60 + n + 9 * k + 4 - (60 + n) = 9 * k + 4 := by omega
    have hmod : (9 * k + 4) % 9 = 4 := by omega
    have hdiv9 : (9 * k + 4) / 9 = k := by omega
    simp only [hd, hm, hs, hnot, hr, hmod, hdiv9, ↓reduceDIte, ↓reduceIte]
  have hσ_oddFT : ∀ (s : ℕ) (hs : s < S) (k : ℕ) (hk : k < n), σ (oddFTVar n s k) = false := by
    intro s hs k hk
    have heq : oddFTVar n s k = stepBase n s + (60 + n + 9 * k) := by rw [oddFTVar_eq]; omega
    have hlt : 60 + n + 9 * k < stepStride n := by rw [stepStride_eq]; omega
    obtain ⟨hd, hm⟩ := hdiv s _ hlt
    rw [heq]; dsimp only [σ]
    have hnot : ¬(60 + n + 9 * k < 60 + n) := by omega
    have hr : 60 + n + 9 * k - (60 + n) = 9 * k := by omega
    have hmod : (9 * k) % 9 ≠ 4 := by omega
    simp only [hd, hm, hs, hnot, hr, hmod, ↓reduceDIte, ↓reduceIte]
  have hσ_oddFB : ∀ (s : ℕ) (hs : s < S) (k : ℕ) (hk : k < n), σ (oddFBVar n s k) = false := by
    intro s hs k hk
    have heq : oddFBVar n s k = stepBase n s + (60 + n + 9 * k + 5) := by rw [oddFBVar_eq]; omega
    have hlt : 60 + n + 9 * k + 5 < stepStride n := by rw [stepStride_eq]; omega
    obtain ⟨hd, hm⟩ := hdiv s _ hlt
    rw [heq]; dsimp only [σ]
    have hnot : ¬(60 + n + 9 * k + 5 < 60 + n) := by omega
    have hr : 60 + n + 9 * k + 5 - (60 + n) = 9 * k + 5 := by omega
    have hmod : (9 * k + 5) % 9 ≠ 4 := by omega
    simp only [hd, hm, hs, hnot, hr, hmod, ↓reduceDIte, ↓reduceIte]
  refine ⟨σ, fun c hc => ?_⟩
  simp only [compileOps_clauses_eq, List.mem_append] at hc
  rcases hc with ((h | h) | h) | h
  · obtain ⟨p, hp, hc'⟩ := List.mem_flatMap.mp h
    have hzip := List.mem_zipIdx hp
    simp only [Nat.zero_le, tsub_zero, Nat.zero_add, true_and] at hzip
    have hs' : p.2 < S := hzip.1
    have hget : ops[p.2]'hs' = p.1 := hzip.2.symm
    rw [← hget] at hc'
    rw [stepInternalClauses_eq] at hc'
    rcases List.mem_append.mp hc' with hev_cl | hodd_cl
    · cases he : opIsEval (ops[p.2]'hs')
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hev_cl
        have hk := (hops _ (List.getElem_mem hs')).resolve_left (by simp [he])
        apply crossoverClauses_complete
          (a := α (applyOps (ops.take p.2) id (opSwapIdx (ops[p.2]'hs'))))
          (b := α (applyOps (ops.take p.2) id (opSwapIdx (ops[p.2]'hs') + 1))) _ c hev_cl
        intro off hoff
        have hlt : opSwapIdx (ops[p.2]'hs') + off < stepStride n := by rw [stepStride_eq]; omega
        obtain ⟨hd, hm⟩ := hdiv p.2 (opSwapIdx (ops[p.2]'hs') + off) hlt
        rw [Nat.add_assoc]; dsimp only [σ]
        have hlt60 : opSwapIdx (ops[p.2]'hs') + off < 60 + n := by omega
        have ha : ¬(opSwapIdx (ops[p.2]'hs') + off < opSwapIdx (ops[p.2]'hs')) := by omega
        have hb : opSwapIdx (ops[p.2]'hs') + off < opSwapIdx (ops[p.2]'hs') + 49 := by omega
        have hsub : opSwapIdx (ops[p.2]'hs') + off - opSwapIdx (ops[p.2]'hs') = off := by omega
        simp only [hd, hm, hs', hlt60, he, Bool.false_eq_true, ha, hb, hsub, ↓reduceDIte,
          ↓reduceIte]
      · simp only [he, ↓reduceIte] at hev_cl
        apply evalBoxClauses_complete (a := α (applyOps (ops.take p.2) id 0))
          (b := α (applyOps (ops.take p.2) id 1)) (c := α (applyOps (ops.take p.2) id 2))
          (hα p.2 hs' he) _ c hev_cl
        intro off hoff
        have hlt : off < stepStride n := by rw [stepStride_eq]; omega
        obtain ⟨hd, hm⟩ := hdiv p.2 off hlt
        dsimp only [σ]
        have hlt60 : off < 60 + n := by omega
        simp only [hd, hm, hs', hlt60, he, hoff, ↓reduceDIte, ↓reduceIte]
    · obtain ⟨j, hj, hjcl⟩ := List.mem_flatMap.mp hodd_cl
      have hj' : j < n := List.mem_range.mp hj
      rcases List.mem_append.mp hjcl with h1 | h2
      · exact eval_forceFalse_of_false (hσ_oddFT p.2 hs' j hj') c h1
      · exact eval_forceFalse_of_false (hσ_oddFB p.2 hs' j hj') c h2
  · obtain ⟨p, hp, hc'⟩ := List.mem_flatMap.mp h
    have hzip := List.mem_zipIdx hp
    simp only [Nat.zero_le, tsub_zero, Nat.zero_add, true_and] at hzip
    have hs' : p.2 < S := hzip.1
    have hget : ops[p.2]'hs' = p.1 := hzip.2.symm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc'
    have hk' : k < n := List.mem_range.mp hk
    rw [← hget]
    simp only [RP3SATClause.eval_eq, hσ_top p.2 hs' (n - 1 - k) (by omega), hσ_oddFT p.2 hs' k hk',
      hσ_oddWire p.2 hs' k hk']
    cases α (applyOps (ops.take (p.2 + 1)) id (n - 1 - k)) <;> decide
  · obtain ⟨p, hp, hc'⟩ := List.mem_flatMap.mp h
    have hzip := List.mem_zipIdx hp
    simp only [Nat.zero_le, tsub_zero, Nat.zero_add, true_and] at hzip
    have hs' : p.2 + 1 < S := by rw [List.length_drop] at hzip; omega
    have hget : ops[p.2 + 1]'hs' = p.1 := by
      have := hzip.2.symm; rw [List.getElem_drop] at this; simpa [Nat.add_comm] using this
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc'
    have hk' : k < n := List.mem_range.mp hk
    rw [← hget]
    have hsub : n - 1 - (n - 1 - k) = k := by omega
    simp only [RP3SATClause.eval_eq, hσ_oddWire p.2 (by omega) (n - 1 - k) (by omega),
      hσ_oddFB p.2 (by omega) (n - 1 - k) (by omega), hσ_bot (p.2 + 1) hs' k hk', hsub]
    cases α (applyOps (ops.take (p.2 + 1)) id k) <;> decide
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    have hk' : k < n := List.mem_range.mp hk
    have hop0_eq : ops.headD (mkEvalOp false false false) = ops[0]'(by omega) := by
      cases ops with
      | nil => exact (hne rfl).elim
      | cons a _ => rfl
    rw [hop0_eq]
    have htakeS : ops.take (ops.length - 1 + 1) = ops := by
      rw [show ops.length - 1 + 1 = ops.length by omega, List.take_length]
    simp only [RP3SATClause.eval_eq, hσ_bot 0 (by omega) (n - 1 - k) (by omega),
      hσ_oddFT (ops.length - 1) (by omega) k hk', hσ_oddWire (ops.length - 1) (by omega) k hk',
      List.take_zero, applyOps, id_eq, htakeS, hret]
    cases α (n - 1 - k) <;> decide

end Papers.arxiv_1809_07214
