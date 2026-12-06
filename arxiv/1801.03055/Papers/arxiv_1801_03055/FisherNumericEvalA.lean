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
# Kernel Evaluation of Fisher Mesh Chunks 1–3 (`[-19/1000, 4]`)

Kernel verification (`decide +kernel`) of segments `stChunk0 → stChunk1 → stChunk2 → stChunk3`
covering `[-19/1000, 4]` in 576 second-order steps.
-/

public section

namespace Papers.arxiv_1801_03055

section KernelEvalChunksA

/-- Chunk 1 runner (`-19/1000` to `0.2`, 266 steps). -/
@[expose] def runChunk1 : Option MeshState :=
  match runSeg 1 4000 76 stChunk0 with
  | none => none
  | some s1 =>
      match runSeg 1 2000 80 s1 with
      | none => none
      | some s2 =>
          match runSeg 1 1000 60 s2 with
          | none => none
          | some s3 => runSeg 1 500 50 s3

/-- Chunk 2 runner (`0.2` to `1.8`, 164 steps). -/
@[expose] def runChunk2 : Option MeshState :=
  match runSeg 1 125 100 stChunk1 with
  | none => none
  | some s1 => runSeg 1 80 64 s1

/-- Chunk 3 runner (`1.8` to `4.0`, 146 steps). -/
@[expose] def runChunk3 : Option MeshState :=
  match runSeg 1 80 96 stChunk2 with
  | none => none
  | some s1 => runSeg 1 50 50 s1

/-- Boolean check for Chunk 1. -/
@[expose] def runChunk1Ok : Bool := eqOptMeshState runChunk1 stChunk1

/-- Boolean check for Chunk 2. -/
@[expose] def runChunk2Ok : Bool := eqOptMeshState runChunk2 stChunk2

/-- Boolean check for Chunk 3. -/
@[expose] def runChunk3Ok : Bool := eqOptMeshState runChunk3 stChunk3

/-- Kernel verification of Chunk 1. -/
theorem runChunk1_eq : runChunk1 = some stChunk1 :=
  eqOptMeshState_eq (by decide +kernel : runChunk1Ok = true)

/-- Kernel verification of Chunk 2. -/
theorem runChunk2_eq : runChunk2 = some stChunk2 :=
  eqOptMeshState_eq (by decide +kernel : runChunk2Ok = true)

/-- Kernel verification of Chunk 3. -/
theorem runChunk3_eq : runChunk3 = some stChunk3 :=
  eqOptMeshState_eq (by decide +kernel : runChunk3Ok = true)

/-- Unfolding equation for `runChunk1`. -/
theorem runChunk1_def :
    runChunk1 =
      match runSeg 1 4000 76 stChunk0 with
      | none => none
      | some s1 =>
          match runSeg 1 2000 80 s1 with
          | none => none
          | some s2 =>
              match runSeg 1 1000 60 s2 with
              | none => none
              | some s3 => runSeg 1 500 50 s3 := by
  delta runChunk1; rfl

/-- Unfolding equation for `runChunk2`. -/
theorem runChunk2_def :
    runChunk2 =
      match runSeg 1 125 100 stChunk1 with
      | none => none
      | some s1 => runSeg 1 80 64 s1 := by
  delta runChunk2; rfl

/-- Unfolding equation for `runChunk3`. -/
theorem runChunk3_def :
    runChunk3 =
      match runSeg 1 80 96 stChunk2 with
      | none => none
      | some s1 => runSeg 1 50 50 s1 := by
  delta runChunk3; rfl

end KernelEvalChunksA

end Papers.arxiv_1801_03055
