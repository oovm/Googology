/**
 * Community example: a BMS step, its parent and the copied columns.
 *
 * One executable script, one independent expectation. The public SDK path is
 * `bms.parse → fundamentalSequence().sample({ take: 2 })` plus
 * `mountain(matrix)`; the sample record carries the BM4 good/bad split.
 */

import { runBmsSingleStep } from '../src/examples.js';

process.stdout.write(`${JSON.stringify(runBmsSingleStep(), null, 2)}\n`);
