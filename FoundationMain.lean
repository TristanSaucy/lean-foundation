/-
  FoundationMain.lean
  ===================

  Executable entrypoint for `lake exe foundation-report` (Mathlib-free, Zero Kernel Axioms).
-/

import Foundation

def main : IO Unit := do
  for line in Foundation.renderFoundationReport do
    IO.println line
