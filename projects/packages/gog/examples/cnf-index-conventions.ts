/**
 * Community example: the same `α[n]`, two index origins.
 *
 * One executable script, one independent expectation. The public SDK path is
 * `cnf.parse → fundamentalSequence().sample({ take: 4 })`; the record keeps the
 * original term, actual indices, rule version and truncation state.
 */

import { runCnfIndexConventions } from '../src/examples.js';

process.stdout.write(`${JSON.stringify(runCnfIndexConventions(), null, 2)}\n`);
