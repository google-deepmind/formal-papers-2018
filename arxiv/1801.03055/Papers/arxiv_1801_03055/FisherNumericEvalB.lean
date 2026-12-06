module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Christine E. Heitsch,
   "Deconvolving RNA Base Pairing Signals", arXiv:1801.03055 (v2),
   https://arxiv.org/abs/1801.03055, DOI: https://doi.org/10.1007/s11538-020-00804-0. Original
   paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1801_03055.FisherNumericCore

/-!
# Kernel Evaluation of Fisher Mesh Chunks 4–6 (`[4, 200]`)

Kernel verification (`decide +kernel`) of segments `stChunk3 → stChunk4 → stChunk5 → stChunk6`
covering `[4, 200]` in 490 second-order steps.
-/

public section

namespace Papers.arxiv_1801_03055

section KernelEvalChunksB

/-- Chunk 4 runner (`4.0` to `10.0`, 150 steps). -/
@[expose] def runChunk4 : Option MeshState :=
  match runSeg 1 50 50 stChunk3 with
  | none => none
  | some s1 => runSeg 1 20 100 s1

/-- Chunk 5 runner (`10.0` to `65.0`, 170 steps). -/
@[expose] def runChunk5 : Option MeshState :=
  match runSeg 1 5 100 stChunk4 with
  | none => none
  | some s1 => runSeg 1 2 70 s1

/-- Chunk 6 runner (`65.0` to `200.0`, 170 steps). -/
@[expose] def runChunk6 : Option MeshState :=
  match runSeg 1 2 70 stChunk5 with
  | none => none
  | some s1 => runSeg 1 1 100 s1

/-- Boolean check for Chunk 4. -/
@[expose] def runChunk4Ok : Bool := eqOptMeshState runChunk4 stChunk4

/-- Boolean check for Chunk 5. -/
@[expose] def runChunk5Ok : Bool := eqOptMeshState runChunk5 stChunk5

/-- Boolean check for Chunk 6. -/
@[expose] def runChunk6Ok : Bool := eqOptMeshState runChunk6 stChunk6

/-- Kernel verification of Chunk 4. -/
theorem runChunk4_eq : runChunk4 = some stChunk4 :=
  eqOptMeshState_eq (by decide +kernel : runChunk4Ok = true)

/-- Kernel verification of Chunk 5. -/
theorem runChunk5_eq : runChunk5 = some stChunk5 :=
  eqOptMeshState_eq (by decide +kernel : runChunk5Ok = true)

/-- Kernel verification of Chunk 6. -/
theorem runChunk6_eq : runChunk6 = some stChunk6 :=
  eqOptMeshState_eq (by decide +kernel : runChunk6Ok = true)

/-- Unfolding equation for `runChunk4`. -/
theorem runChunk4_def :
    runChunk4 =
      match runSeg 1 50 50 stChunk3 with
      | none => none
      | some s1 => runSeg 1 20 100 s1 := by
  delta runChunk4; rfl

/-- Unfolding equation for `runChunk5`. -/
theorem runChunk5_def :
    runChunk5 =
      match runSeg 1 5 100 stChunk4 with
      | none => none
      | some s1 => runSeg 1 2 70 s1 := by
  delta runChunk5; rfl

/-- Unfolding equation for `runChunk6`. -/
theorem runChunk6_def :
    runChunk6 =
      match runSeg 1 2 70 stChunk5 with
      | none => none
      | some s1 => runSeg 1 1 100 s1 := by
  delta runChunk6; rfl

end KernelEvalChunksB

end Papers.arxiv_1801_03055
