# Hanbali legal theory: domain-scoped deontic reasoning

## First theorem: unresolved evidence is not a default ruling

The existing [Islamic Deontic Algebra (IDA)](https://github.com/larsbx/usul-al-fiqh-deontic-circuits) provides the five-valued `Usul.Hukm`, the taklīfī/waḍʿī question distinction, and the domain default rules in `Usul.Sadi`. This repository specializes the *evidence review before* that rule. It does not reimplement the algebra.

`HanbaliUsul.lean` keeps unresolved, conflicting, positively attested, and receipt-qualified source-silent cases distinct. Coverage and domain classification are now computed from the shared kernel's versioned finite receipts rather than supplied as free certified/classified arguments. It reuses `Hanbali.resolveAt` to preserve complete IDA question keys. An empty candidate catalogue or mismatched key is pending; incomplete source silence is pending; conflict is never converted into permission. When coverage is certified and the domain classified, the existing Sadi Q6 reading computes the candidate ruling. The proofs compose inherited Q6 theorems directly.

The code's `Assessment.candidate` has no validity, admission, or authority semantics. In particular a candidate `mubah` does not imply a valid contract. The scoped default is a formal reading with a review boundary, not an assertion that every jurist applied it identically.

## Source intake and dependency

- [Shared formal kernel](https://github.com/larsbx/hanbali-formal-kernel), importing IDA at a literal revision pin.
- Existing IDA modules: `Usul.IDA`, `Usul.Sadi`, `Usul.Judgement`, `Usul.Typing.IDAJudgment`, `Usul.Typing.IDADerivation`, `Usul.Typing.IDAAdmission`.
- New doctrinal targets: Ibn Qudāma's *Rawḍat al-Nāẓir* and the Taymiyyan *al-Musawwada*. The pinned upstream corpus registry already indexes `ibn_qudama.rawda` / `openiti-rawda-shamela12010` and `al_taymiyya.musawwada` / `openiti-musawwada-shamela11814`. Reuse these IDs; verify exact edition, passage boundaries and source-review status before proving a source correspondence. Do not conflate those texts with the inherited al-Saʿdī reading.

## Open proof obligations

1. Map reviewed source passages to precise domain, act, subject and temporal scopes, preserving alternate readings.
2. Distinguish the inherited normative lattice from legal validity: construct source-bound sabab, shart and māniʿ examples using the existing independent question/answer types.
3. Bind the implemented finite coverage and scope receipt types to independently produced, exact-revision source inventories; prove the chosen inventory substantively complete for each explicitly bounded inquiry.
4. Establish correspondence between domain-specific candidates and the IDA admission/derivation consumer under explicit catalogs.
5. Build negative controls for disputed domain classification, absent facts, unrelated source locators, stale source revisions, conflicting narrations and authorization/normative-validity confusion.

## Verification

Lean 4.34.1; `lake build` checks the domain module, exact finite examples, and reports theorem axiom footprints. The initial results are conditional on reviewed coverage and interpretations; they do not authenticate the sources nor establish a complete Hanbali inference engine.

## Non-vacuity (USUL-01)

An empty ordered catalogue may replay exactly in the general kernel. Here assessmentCoverage withholds both explicit and silence-based candidates when there are no declared rules. The exception list may be empty. This is a conservative local choice, not a proof of search completeness. The silence constructor remains a conditional input, not a result of a text search. Binding the inventory and its review to the exact IDA scope, profile and active registry remains open.
