# Third-party notices

The source files below retain the original notices and describe the changes made for this project. The [Apache License 2.0 text](Papers/Shared/GraphTheory/LICENSE-Apache-2.0.txt) accompanies the first three modules.

- [Packing](Papers/Shared/GraphTheory/Packing.lean) adapts the packing definition from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/ea085ee0475d03a3d69f2dd007a0fb1fcb1ce60a) to two vertex types and adds partial packings and cardinality lemmas. Copyright 2026 The Formal Conjectures Authors.
- [Sauer–Spencer](Papers/Shared/GraphTheory/SauerSpencer.lean) adapts [Wentao Li's proof](https://github.com/VictorLiwentao/fc-palomar-proofs/tree/b452164b17ccd6ed00110e9610a3cc023611d326) to the project's packing predicate and two vertex types of equal size. Copyright 2026 The Formal Conjectures Authors. Copyright 2026 Wentao Li.
- [Hajnal–Szemerédi](Papers/Shared/GraphTheory/HajnalSzemeredi.lean) adapts [PaperLib from Google DeepMind Formal Papers](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SimpleGraph/HajnalSzemeredi.lean). It exposes intermediate proofs for auditing and handles the one-color case separately.
- [Scarf](Papers/Shared/Combinatorics/Scarf.lean) adapts [Math_XMUM's proof](https://github.com/math-xmum/Brouwer/blob/0733484a2d5abc562d22dadd403e8a9006730448/Gametheory/Scarf.lean) for the pinned Lean version. Copyright (c) 2025 Math_XMUM. The full MIT license is included in the file.

Lean, Mathlib and other build dependencies retain their respective licenses. These notices apply to the identified material.
