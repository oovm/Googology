/**
 * Research ledger for OpenGoogology.
 *
 * A record is an evidence container, not a mathematical result. It names the
 * public source, the claim under audit, what this build can reproduce, and the
 * proof or reproduction obligation that is still open.
 */

/** What kind of record this is. */
export type ResearchState =
    | 'implementation-retracted'
    | 'implementation-divergence-unreproduced'
    | 'community-claim-unverified'
    | 'source-marked-erroneous';

/** One public source cited by a record. */
export interface ResearchSource {
    readonly label: string;
    readonly url: string;
    readonly kind: 'commit' | 'wiki' | 'paper' | 'tool' | 'discussion';
}

/** A recorded first difference between two runs or two rules. */
export interface ResearchDivergence {
    readonly step: number;
    readonly from: string;
    readonly to: string;
    readonly detail: string;
    readonly evidence: string;
}

/** One item in the per-case reproduction checklist. */
export interface ResearchChecklistItem {
    readonly id: string;
    readonly label: string;
    readonly state: 'pending' | 'done' | 'not-applicable';
}

/** One copied column in a parameterized bad-part model. */
export interface ResearchCopy {
    readonly k: number;
    readonly column: string;
}

/** A transcribed copy model for one column of a bad part. */
export interface ResearchCopyModel {
    readonly column: string;
    readonly columnIndex: number;
    readonly rows: number;
    readonly closure: string;
    readonly copies: readonly ResearchCopy[];
    readonly constantFold: {
        readonly prediction: string;
        readonly firstDifference: {
            readonly k: number;
            readonly row: number;
            readonly observed: number;
            readonly predicted: number;
            readonly note: string;
        };
    };
    readonly parentChain: {
        readonly status: 'exported-finite' | 'not-exported';
        readonly question: string;
        readonly note: string;
    };
    readonly ordinalParameter: {
        readonly naive: string;
        readonly community: string;
        readonly status: 'open';
        readonly observed: string;
        readonly question: string;
        readonly note: string;
    };
}

/** One record in the research ledger. */
export interface ResearchCase {
    readonly id: string;
    readonly title: string;
    readonly state: ResearchState;
    readonly system: string;
    readonly question: string;
    readonly input: string;
    readonly ruleVersion: string;
    readonly ruleStatus: 'not-frozen' | 'implementation-specific' | 'unverified';
    readonly claim: {
        readonly text: string;
        readonly source: string;
        readonly kind: 'implementation-note' | 'community-claim' | 'editorial-warning';
    };
    readonly reproduction: {
        readonly status: 'blocked' | 'not-run' | 'computed-finite';
        readonly blocker?: string;
        readonly note: string;
    };
    readonly firstDivergence?: ResearchDivergence;
    readonly whatItWouldRefute: string;
    readonly proofGaps: readonly string[];
    readonly checklist: readonly ResearchChecklistItem[];
    readonly sources: readonly ResearchSource[];
    readonly notes: readonly string[];
    readonly copyModel?: ResearchCopyModel;
}

/** Shared warning printed with every listing. */
export const RESEARCH_NOTICE =
    'Records name public sources and open obligations. They are not counterexamples, proofs or calibrated ordinals.';

const heightOneBlocker = 'bms/out-of-domain';

const bmsSources: readonly ResearchSource[] = [
    {
        label: 'BMS lifting note',
        url: 'https://wiki.googology.top/index.php/在OCF中引入BMS(0)(1,1,1(2,1)(1,1,1)提升)',
        kind: 'wiki',
    },
    {
        label: 'BMS wiki entry',
        url: 'https://wiki.googology.top/index.php/BMS',
        kind: 'wiki',
    },
    {
        label: 'BM4 well-order paper',
        url: 'https://arxiv.org/abs/2307.04606',
        kind: 'paper',
    },
];

/** Current records, in display order. */
export const RESEARCH_CASES: readonly ResearchCase[] = [
    {
        id: 'bms-three-row-lifting',
        title: 'Three-row lifting: fixed increment or changed copy?',
        state: 'community-claim-unverified',
        system: 'BM4 / third row',
        question:
            'Why does appending (1,1,1) to this context not add a fixed Ω_ω term?',
        input: '(0,0,0)(1,1,1)(2,1,0)(1,1,1)',
        ruleVersion: 'BM4, community column notation; the three-row rule version is not frozen in this build',
        ruleStatus: 'not-frozen',
        claim: {
            text: 'ψ((Ω_ω)²)',
            source: 'BMS lifting note',
            kind: 'community-claim',
        },
        reproduction: {
            status: 'computed-finite',
            note: 'The finite BM4 rules run at index 2 and export the block record. The copied projection of (2,1,0) is (3,2,0), then (4,3,0), with Delta = (1,1,0) applied only at the ascension cells. This checks the finite copy family, not the ordinal claim.',
        },
        whatItWouldRefute:
            'A reproducible step where appending (1,1,1) adds one fixed Ω_ω term would refute the fixed-increment sentence. It would not by itself prove or refute the claimed ψ((Ω_ω)²) calibration.',
        proofGaps: [
            'Pin the exact BOCF version and its fundamental sequences.',
            'Export the ancestor and copy trace for every step.',
            'Show the expansion family is cofinal in the claimed ordinal.',
            'Separate a failed fixed-increment lemma from a failed exact calibration.',
        ],
        checklist: [
            { id: 'source', label: 'Public source pinned', state: 'done' },
            { id: 'rule-version', label: 'Three-row rule version frozen', state: 'pending' },
            { id: 'reference-expansion', label: 'Reference expansion transcribed', state: 'pending' },
            { id: 'ancestor-trace', label: 'Ancestor, copy and column-change trace exported', state: 'done' },
            { id: 'first-divergence', label: 'First divergence recorded', state: 'pending' },
            { id: 'cofinality', label: 'Cofinality of the expansion family checked', state: 'pending' },
            { id: 'verdict', label: 'Independent verdict on the specific claim', state: 'pending' },
        ],
        sources: bmsSources,
        notes: [
            'The community table is a claim, not a theorem in this build.',
            'The finite BM4 engine at index 2 reproduces the copied projection (2,1,0), (3,2,0), (4,3,0) with per-row delta (1,1,0) at the ascension cells.',
            'Finite agreement of expansions is not a proof of cofinality or of the claimed ordinal calibration.',
        ],
        copyModel: {
            column: '(2,1,0)',
            columnIndex: 2,
            rows: 3,
            closure: '(2 + k, 1 + k, 0)',
            copies: [
                { k: 0, column: '(2,1,0)' },
                { k: 1, column: '(3,2,0)' },
                { k: 2, column: '(4,3,0)' },
            ],
            constantFold: {
                prediction: '(2,1,0), (2,1,0), (2,1,0), ...',
                firstDifference: {
                    k: 1,
                    row: 1,
                    observed: 2,
                    predicted: 1,
                    note: 'The second row is 2 in the first copy, not 1. That row takes part in the later parent search, so this is not an inert data difference.',
                },
            },
            parentChain: {
                status: 'exported-finite',
                question: 'Which ancestor chain forces the second row to add 1 on each copy?',
                note: 'The finite BM4 engine exports the copied columns and ascension cells. Which ordinal ancestor forces the row increase, and whether it yields the community ordinal, remain open.',
            },
            ordinalParameter: {
                naive: 'ψ(Ω_ω · Ω + Ω_ω)',
                community: 'ψ((Ω_ω)²)',
                status: 'open',
                observed: 'the second-row offset 1 + k',
                question: 'Which OCF subterm receives k?',
                note: 'The copy model fixes the column family only. It does not prove that the community ordinal is the exact calibration, and it does not decide whether k enters an inner ψ argument, a folding subscript or an outer sum.',
            },
        },
    },
    {
        id: 'bms4-part6',
        title: 'Four-row analysis Part 6: first wrong equation after (0)(1,1,1,1)',
        state: 'source-marked-erroneous',
        system: 'BM4 / fourth row',
        question:
            'The page says its analysis contains errors. Which equation is the earliest reproducible error after the four-row boundary?',
        input: '(0)(1,1,1,1)',
        ruleVersion: 'BM4, community four-row analysis; the rule version is not frozen in this build',
        ruleStatus: 'not-frozen',
        claim: {
            text: 'The page states that its analysis contains errors; it does not name a first wrong equation or a counterexample.',
            source: 'BMS analysis Part 6',
            kind: 'editorial-warning',
        },
        reproduction: {
            status: 'blocked',
            blocker: heightOneBlocker,
            note: 'Four-row expansion is outside this build. The page warning is recorded, but no equation is re-run.',
        },
        whatItWouldRefute:
            'A witness that reproduces the earliest wrong equation would refute that equation and identify affected later formulas. A later error alone does not locate the first one.',
        proofGaps: [
            'Locate the first wrong equation, not merely a wrong later row.',
            'State which earlier equations remain independent of it.',
            'Record whether the failure is an expansion error, an order error, or a missing cofinality proof.',
        ],
        checklist: [
            { id: 'source', label: 'Page and history pinned', state: 'done' },
            { id: 'warning-date', label: 'Warning date recorded', state: 'done' },
            { id: 'rule-version', label: 'Four-row rule version frozen', state: 'pending' },
            { id: 'reference-expansion', label: 'Reference expansion transcribed', state: 'pending' },
            { id: 'first-divergence', label: 'Earliest wrong equation recorded', state: 'pending' },
            { id: 'scope', label: 'Affected downstream formulas delimited', state: 'pending' },
            { id: 'verdict', label: 'Independent verdict on the first error', state: 'pending' },
        ],
        sources: [
            {
                label: 'BMS analysis Part 6',
                url: 'https://wiki.googology.top/index.php/BMS分析Part6',
                kind: 'wiki',
            },
            {
                label: 'BMS analysis Part 6 history',
                url: 'https://wiki.googology.top/index.php/BMS分析Part6?action=history',
                kind: 'wiki',
            },
            ...bmsSources,
        ],
        notes: [
            'The page warning says the analysis contains errors; it does not say every equation is wrong.',
            'The history records the warning added on 2026-10-07, as reported by the reviewed source.',
            'No first error is recorded here because no independently reproduced witness was found.',
        ],
    },
    {
        id: 'bms4-part7',
        title: 'Four-row analysis Part 7: first wrong equation after (0)(1,1,1,1)(2,2)',
        state: 'source-marked-erroneous',
        system: 'BM4 / fourth row',
        question:
            'The page says its analysis contains errors. Which projection or folding equation fails first?',
        input: '(0)(1,1,1,1)(2,2)',
        ruleVersion: 'BM4, community four-row analysis; the rule version is not frozen in this build',
        ruleStatus: 'not-frozen',
        claim: {
            text: 'The page states that its analysis contains errors; it does not name a first wrong equation or a counterexample.',
            source: 'BMS analysis Part 7',
            kind: 'editorial-warning',
        },
        reproduction: {
            status: 'blocked',
            blocker: heightOneBlocker,
            note: 'Four-row expansion is outside this build. The page warning is recorded, but no equation is re-run.',
        },
        whatItWouldRefute:
            'A reproduced earliest failing equation would refute that equation and mark the downstream formulas that depend on it. The warning alone does not refute the whole table.',
        proofGaps: [
            'Locate the first failing projection or folding equation.',
            'Record the exact OCF and reflection notation used by the page.',
            'Separate a missing proof from a demonstrated false statement.',
        ],
        checklist: [
            { id: 'source', label: 'Page and history pinned', state: 'done' },
            { id: 'warning-date', label: 'Warning date recorded', state: 'done' },
            { id: 'rule-version', label: 'Four-row rule version frozen', state: 'pending' },
            { id: 'notation', label: 'OCF and reflection notation recorded', state: 'pending' },
            { id: 'first-divergence', label: 'Earliest failing equation recorded', state: 'pending' },
            { id: 'scope', label: 'Affected downstream formulas delimited', state: 'pending' },
            { id: 'verdict', label: 'Independent verdict on the first error', state: 'pending' },
        ],
        sources: [
            {
                label: 'BMS analysis Part 7',
                url: 'https://wiki.googology.top/index.php/BMS分析Part7',
                kind: 'wiki',
            },
            {
                label: 'BMS analysis Part 7 history',
                url: 'https://wiki.googology.top/index.php/BMS分析Part7?action=history',
                kind: 'wiki',
            },
            ...bmsSources,
        ],
        notes: [
            'The page warning says the analysis contains errors; it does not say every equation is wrong.',
            'The history records the warning added on 2026-10-07, as reported by the reviewed source.',
            'No first error is recorded here because no independently reproduced witness was found.',
        ],
    },
    {
        id: 'bms4-retraction',
        title: 'Implementation retraction: BM4 logic corrected, other versions removed',
        state: 'implementation-retracted',
        system: 'BM4 / implementation history',
        question:
            'Which matrix and expansion index first selected a different parent or bad root after the version support was removed?',
        input: 'not isolated in the reviewed material',
        ruleVersion: 'Cream-CN implementation before and after commit 32ec486; BM4 only after the change',
        ruleStatus: 'implementation-specific',
        claim: {
            text: 'The commit says the BM4 logic was corrected and other BMS versions were temporarily removed.',
            source: 'Cream-CN commit 32ec486',
            kind: 'implementation-note',
        },
        reproduction: {
            status: 'not-run',
            note: 'The commit establishes a support retraction. It does not establish that the removed versions are mathematically invalid, and no minimal matrix was found in the reviewed material.',
        },
        whatItWouldRefute:
            'A reproducible old run that first picks a different parent would document an implementation divergence. It would not refute a mathematical rule without an independent rule-based verdict.',
        proofGaps: [
            'Find the minimal matrix and expansion index.',
            'Rerun the old and new builds with fixed inputs.',
            'Have the divergence judged by the original rule or an independent reference.',
        ],
        checklist: [
            { id: 'source', label: 'Commit pinned', state: 'done' },
            { id: 'input', label: 'Minimal matrix isolated', state: 'pending' },
            { id: 'old-run', label: 'Old implementation rerun', state: 'pending' },
            { id: 'new-run', label: 'New implementation rerun', state: 'pending' },
            { id: 'first-divergence', label: 'First differing parent or bad root recorded', state: 'pending' },
            { id: 'verdict', label: 'Mathematical verdict separated from the retraction', state: 'pending' },
        ],
        sources: [
            {
                label: 'Cream-CN commit 32ec486',
                url: 'https://github.com/Cream-CN/GoogologyExpander/commit/32ec486995c569c8b01e6174242507f77608254a',
                kind: 'commit',
            },
        ],
        notes: [
            'A support retraction is evidence about an implementation, not a counterexample to a rule.',
            'The reviewed material did not contain a minimal matrix for this retraction.',
        ],
    },
    {
        id: 'yseq-parent-1212',
        title: 'Y sequence: first differing parent edge on 1,2,1,2',
        state: 'implementation-divergence-unreproduced',
        system: 'Y sequence',
        question:
            'At which parent edge do the old and new implementations first differ on the input 1,2,1,2?',
        input: '1, 2, 1, 2',
        ruleVersion: 'koteitan/yseq at commit 463a124; the patch adds a positive-candidate condition',
        ruleStatus: 'implementation-specific',
        claim: {
            text: 'The patch names the input 1,2,1,2 and requires the parent candidate to be positive.',
            source: 'koteitan/yseq commit 463a124',
            kind: 'implementation-note',
        },
        reproduction: {
            status: 'not-run',
            note: 'The patch was read but the old and new outputs were not rerun. The author original rule was not independently checked.',
        },
        whatItWouldRefute:
            'A rerun of both versions would locate the first differing parent edge. That difference alone does not decide which rule is mathematically correct.',
        proofGaps: [
            'Rerun both implementations on the named input.',
            'Record the first differing parent edge, not just the final term.',
            'Check the original rule before assigning mathematical blame.',
        ],
        checklist: [
            { id: 'source', label: 'Patch pinned', state: 'done' },
            { id: 'old-run', label: 'Old implementation rerun', state: 'pending' },
            { id: 'new-run', label: 'New implementation rerun', state: 'pending' },
            { id: 'first-divergence', label: 'First differing parent edge recorded', state: 'pending' },
            { id: 'rule-check', label: 'Author original rule checked', state: 'pending' },
            { id: 'verdict', label: 'Mathematical verdict separated from the implementation difference', state: 'pending' },
        ],
        sources: [
            {
                label: 'koteitan/yseq commit 463a124',
                url: 'https://github.com/koteitan/yseq/commit/463a12483b87a770f725572fc44ccaa46be1c5dd',
                kind: 'commit',
            },
            {
                label: 'Naruyoko Y / ω-Y tools',
                url: 'https://naruyoko.github.io/googology/',
                kind: 'tool',
            },
        ],
        notes: [
            'A tool with a mountain view or expander is not a criterion. The domain and rule version must match before outputs are compared.',
            'A converter does not imply order preservation over its whole domain from a few samples.',
        ],
    },
];

/** Returns the ledger in display order. */
export function researchCases(): readonly ResearchCase[] {
    return RESEARCH_CASES;
}

/** Looks up one record by id. */
export function researchCase(id: string): ResearchCase | undefined {
    return RESEARCH_CASES.find((record) => record.id === id);
}
