import HanbaliFormalKernel
import Usul.Sadi
import Usul.Judgement

namespace Hanbali.UsulTheory

/-- Review outcomes deliberately distinguish missing knowledge from checked
    source silence. The latter still depends on a finite receipt whose declared
    universe and interpretation remain external review obligations. -/
inductive ReviewedEvidence where
  | unresolved | conflicting | attested (ruling : Usul.Hukm) | sourceSilence
  deriving DecidableEq, Repr

inductive Assessment where
  | pending | conflict | candidate (ruling : Usul.Hukm)
  deriving DecidableEq, Repr

abbrev CoverageReceipt := FiniteCoverageReceipt Nat Nat

/-- An empty catalogue can replay exactly, but provides no evidence of search. -/
def assessmentCoverage (coverage : CoverageReceipt) : Coverage :=
  if coverage.declaredRules = [] then .incomplete else verifyCoverage coverage

/-- This returns a candidate normative result, not a validity judgement.
    Coverage and domain are computed from shared-kernel receipts rather than
    accepted as free certified/classified arguments. -/
def assess (coverage : CoverageReceipt) (scope : ScopeClassificationReceipt) :
    ReviewedEvidence → Assessment
  | .conflicting => .conflict
  | .unresolved => .pending
  | .attested ruling =>
    match assessmentCoverage coverage, verifiedDomain scope with
    | .certified, some d => .candidate (Usul.Sadi.ruled d (some ruling))
    | _, _ => .pending
  | .sourceSilence =>
    match assessmentCoverage coverage, verifiedDomain scope with
    | .certified, some d => .candidate (Usul.Sadi.ruled d none)
    | _, _ => .pending

/-- An empty or uncertain review cannot supply source silence. -/
def fromOutcome : Outcome Usul.Hukm → ReviewedEvidence
  | .selected ruling _ => .attested ruling
  | .unresolved _ => .unresolved
  | .conflict _ => .conflicting

theorem no_consensus_means_no_silence (o : Outcome Usul.Hukm) :
    fromOutcome o ≠ .sourceSilence := by cases o <;> simp [fromOutcome]

/-- Inquiries are keyed by the complete inherited IDA key. Key mismatches
    are pending rather than incorrectly merged into a legal disagreement. -/
def assessCandidates (coverage : CoverageReceipt) (scope : ScopeClassificationReceipt)
    (inquiry : Usul.IDA.Key) (rows : List (Usul.IDA.Key × Candidate Usul.Hukm)) :
    Assessment :=
  match resolveAt inquiry rows with
  | none => .pending
  | some reviewed => assess coverage scope (fromOutcome reviewed)

theorem empty_candidates_pending (coverage : CoverageReceipt)
    (scope : ScopeClassificationReceipt) (inquiry : Usul.IDA.Key) :
    assessCandidates coverage scope inquiry [] = .pending := rfl

theorem incomplete_silence_pending (coverage : CoverageReceipt)
    (scope : ScopeClassificationReceipt)
    (h : assessmentCoverage coverage = .incomplete) :
    assess coverage scope .sourceSilence = .pending := by
  cases hd : verifiedDomain scope <;> simp only [assess, h, hd]

theorem unclassified_silence_pending (coverage : CoverageReceipt)
    (scope : ScopeClassificationReceipt)
    (h : verifiedDomain scope = none) :
    assess coverage scope .sourceSilence = .pending := by
  cases hc : assessmentCoverage coverage <;> simp only [assess, hc, h]

theorem empty_inventory_pending (coverage : CoverageReceipt)
    (scope : ScopeClassificationReceipt) (h : coverage.declaredRules = []) :
    assess coverage scope .sourceSilence = .pending := by
  apply incomplete_silence_pending
  simp [assessmentCoverage, h]

theorem unresolved_pending (coverage : CoverageReceipt)
    (scope : ScopeClassificationReceipt) :
    assess coverage scope .unresolved = .pending := rfl

theorem conflict_not_defaulted (coverage : CoverageReceipt)
    (scope : ScopeClassificationReceipt) :
    assess coverage scope .conflicting = .conflict := rfl

/-- Every candidate output requires valid finite coverage and classification
    receipts. This does not prove the declared catalogue substantively complete
    or authenticate any source reference contained in the scope receipt. -/
theorem candidate_requires_valid_receipts (coverage : CoverageReceipt)
    (scope : ScopeClassificationReceipt) (evidence : ReviewedEvidence)
    (ruling : Usul.Hukm)
    (h : assess coverage scope evidence = .candidate ruling) :
    coverage.Valid ∧ scope.Valid := by
  cases hc : assessmentCoverage coverage with
  | incomplete =>
    cases evidence <;> simp [assess, hc] at h
  | certified =>
    have valid : coverage.Valid := by
      apply (verifyCoverage_certified_iff coverage).mp
      unfold assessmentCoverage at hc
      split at hc
      · contradiction
      · exact hc
    refine ⟨valid, (verifiedDomain_ne_none_iff scope).mp ?_⟩
    intro hd
    cases evidence <;> simp [assess, hc, hd] at h

theorem worship_default (coverage : CoverageReceipt)
    (scope : ScopeClassificationReceipt)
    (hc : assessmentCoverage coverage = .certified)
    (hs : verifiedDomain scope = some .ibada) :
    assess coverage scope .sourceSilence = .candidate .haram := by
  simpa [assess, hc, hs] using
    congrArg Assessment.candidate Usul.Sadi.q06_no_worship_without_dalil

theorem custom_default (coverage : CoverageReceipt)
    (scope : ScopeClassificationReceipt)
    (hc : assessmentCoverage coverage = .certified)
    (hs : verifiedDomain scope = some .ada) :
    assess coverage scope .sourceSilence = .candidate .mubah := by
  simpa [assess, hc, hs] using
    congrArg Assessment.candidate Usul.Sadi.q06_customs_permitted_by_default

theorem explicit_dalil_prevails (coverage : CoverageReceipt)
    (scope : ScopeClassificationReceipt) (d : Usul.Domain) (ruling : Usul.Hukm)
    (hc : assessmentCoverage coverage = .certified)
    (hs : verifiedDomain scope = some d) :
    assess coverage scope (.attested ruling) = .candidate ruling := by
  simpa [assess, hc, hs] using
    congrArg Assessment.candidate (Usul.Sadi.q06_dalil_prevails d ruling)

/- Synthetic receipt shapes only; no historical source authentication. -/
def syntheticSource : SourceRef :=
  ⟨1, List.replicate 32 0, 100, 8, 12, List.replicate 32 0⟩

def completeCoverage : CoverageReceipt :=
  { version := 1
    declaredRules := [1, 2]
    replayedRules := [1, 2]
    declaredExceptions := [3]
    replayedExceptions := [3] }

def adaScope : ScopeClassificationReceipt :=
  { version := 1, domain := some .ada, sources := [syntheticSource] }

def ibadaScope : ScopeClassificationReceipt :=
  { adaScope with domain := some .ibada }

def emptyInventory : CoverageReceipt := ⟨1, [], [], [], []⟩

example : verifyCoverage emptyInventory = .certified := by decide
example : assess emptyInventory adaScope .sourceSilence = .pending := by decide
example : assess emptyInventory ibadaScope .sourceSilence = .pending := by decide
example : assess completeCoverage adaScope .sourceSilence = .candidate .mubah := by decide
example : assess completeCoverage ibadaScope .sourceSilence = .candidate .haram := by decide
example : assess {completeCoverage with version := 0} adaScope .sourceSilence = .pending := by decide
example : assess {completeCoverage with replayedRules := [1]} adaScope .sourceSilence = .pending := by decide
example : assess {completeCoverage with replayedExceptions := []} adaScope .sourceSilence = .pending := by decide
example : assess {completeCoverage with replayedRules := [1,1]} adaScope .sourceSilence = .pending := by decide
example : assess completeCoverage {adaScope with version := 0} .sourceSilence = .pending := by decide
example : assess completeCoverage {adaScope with domain := none} .sourceSilence = .pending := by decide
example : assess completeCoverage {adaScope with sources := []} .sourceSilence = .pending := by decide
example : assess completeCoverage adaScope .unresolved = .pending := by decide
example : assess completeCoverage ibadaScope .conflicting = .conflict := by decide
example : assess completeCoverage ibadaScope (.attested .wajib) = .candidate .wajib := by decide

#print axioms no_consensus_means_no_silence
#print axioms empty_candidates_pending
#print axioms empty_inventory_pending
#print axioms incomplete_silence_pending
#print axioms unclassified_silence_pending
#print axioms unresolved_pending
#print axioms conflict_not_defaulted
#print axioms candidate_requires_valid_receipts
#print axioms worship_default
#print axioms custom_default
#print axioms explicit_dalil_prevails

end Hanbali.UsulTheory
