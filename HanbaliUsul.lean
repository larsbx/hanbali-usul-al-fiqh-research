import HanbaliFormalKernel
import Usul.Sadi
import Usul.Judgement

namespace Hanbali.UsulTheory

/-- Review outcomes deliberately distinguish missing knowledge from certified
    source silence. Only the latter may invoke the inherited domain default. -/
inductive ReviewedEvidence where
  | unresolved | conflicting | attested (ruling : Usul.Hukm) | sourceSilence
  deriving DecidableEq, Repr

inductive Assessment where
  | pending | conflict | candidate (ruling : Usul.Hukm)
  deriving DecidableEq, Repr

/-- This returns a candidate normative result, not a validity judgement.
    The caller must establish the coverage and interpretation separately. -/
def assess (coverage : Coverage) (domain : Option Usul.Domain) :
    ReviewedEvidence → Assessment
  | .conflicting => .conflict
  | .unresolved => .pending
  | .attested ruling =>
    match coverage, domain with
    | .certified, some d => .candidate (Usul.Sadi.ruled d (some ruling))
    | _, _ => .pending
  | .sourceSilence =>
    match coverage, domain with
    | .certified, some d => .candidate (Usul.Sadi.ruled d none)
    | _, _ => .pending

/-- An empty or uncertain review cannot supply the special source-silence
    constructor. That requires an external, reviewed coverage assertion. -/
def fromOutcome : Outcome Usul.Hukm → ReviewedEvidence
  | .selected ruling _ => .attested ruling
  | .unresolved _ => .unresolved
  | .conflict _ => .conflicting

theorem no_consensus_means_no_silence (o : Outcome Usul.Hukm) :
    fromOutcome o ≠ .sourceSilence := by cases o <;> simp [fromOutcome]

/-- Inquiries are keyed by the complete inherited IDA key. Key mismatches
    are pending rather than incorrectly merged into a legal disagreement. -/
def assessCandidates (coverage : Coverage) (domain : Option Usul.Domain)
    (inquiry : Usul.IDA.Key) (rows : List (Usul.IDA.Key × Candidate Usul.Hukm)) :
    Assessment :=
  match resolveAt inquiry rows with
  | none => .pending
  | some reviewed => assess coverage domain (fromOutcome reviewed)

theorem empty_candidates_pending (coverage : Coverage) (domain : Option Usul.Domain)
    (inquiry : Usul.IDA.Key) :
    assessCandidates coverage domain inquiry [] = .pending := rfl

theorem incomplete_silence_pending (d : Option Usul.Domain) :
    assess .incomplete d .sourceSilence = .pending := by
  cases d <;> rfl

theorem unresolved_pending (c : Coverage) (d : Option Usul.Domain) :
    assess c d .unresolved = .pending := rfl

theorem conflict_not_defaulted (c : Coverage) (d : Option Usul.Domain) :
    assess c d .conflicting = .conflict := rfl

theorem worship_default :
    assess .certified (some .ibada) .sourceSilence = .candidate .haram := by
  exact congrArg Assessment.candidate Usul.Sadi.q06_no_worship_without_dalil

theorem custom_default :
    assess .certified (some .ada) .sourceSilence = .candidate .mubah := by
  exact congrArg Assessment.candidate Usul.Sadi.q06_customs_permitted_by_default

theorem explicit_dalil_prevails (d : Usul.Domain) (h : Usul.Hukm) :
    assess .certified (some d) (.attested h) = .candidate h := by
  exact congrArg Assessment.candidate (Usul.Sadi.q06_dalil_prevails d h)

example : assess .incomplete (some .ada) .sourceSilence = .pending := by decide
example : assess .certified none .sourceSilence = .pending := by decide
example : assess .certified (some .ada) .unresolved = .pending := by decide
example : assess .certified (some .ibada) .conflicting = .conflict := by decide
example : assess .certified (some .ibada) (.attested .wajib) = .candidate .wajib := by decide
example : assess .certified (some .ada) (.attested .haram) = .candidate .haram := by decide

#print axioms no_consensus_means_no_silence
#print axioms empty_candidates_pending
#print axioms incomplete_silence_pending
#print axioms unresolved_pending
#print axioms conflict_not_defaulted
#print axioms worship_default
#print axioms custom_default
#print axioms explicit_dalil_prevails

end Hanbali.UsulTheory
