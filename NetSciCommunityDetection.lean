module

public import NetSciCommunityDetection.LocalMoving

/-! # What the papers on community detection share

The definitions and results that two or more of this hub's papers use, and that the root library
`NetworkScience` does not hold: a result that only one paper uses stays in that paper's repository,
and one that papers of several hubs use goes to `NetworkScience`.

* `NetSciCommunityDetection.LocalMoving`: rounds of strictly improving moves stop at a local
  optimum.

Every module of this library is under `NetSciCommunityDetection/`, and imports only Mathlib, `NetworkScience` and this
library. Its declarations are in Mathlib's namespaces for general mathematics
(`NetSciCommunityDetection/ForMathlib/`), in `External.<Src>` for the results of a cited source
(`NetSciCommunityDetection/External/<Src>/`), and otherwise in the namespace `NetSciCommunityDetection` or in the root's namespace
`NetworkScience`. -/
