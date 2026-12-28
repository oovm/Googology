// Verify that the packed WASM platform package really ships the glue and payload.
//
// `pkg/.gitignore` contains `*`, so npm and pnpm would silently drop the wasm
// section from the tarball without the prepack hook. This check packs the
// package and inspects the archive instead of trusting the working directory.
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const output = fs.mkdtempSync(path.join(os.tmpdir(), 'gog-wasm-pack-'));
const required = [
    'package/src/index.js',
    'package/src/index.d.ts',
    'package/pkg/gog_wasm.js',
    'package/pkg/gog_wasm.d.ts',
    'package/pkg/gog_wasm_bg.wasm',
    // The browser contract ships with the package so an installed copy can be
    // loaded over HTTP without rebuilding the workspace.
    'package/tests/browser/check.mjs',
    'package/tests/browser/serve.mjs',
    'package/tests/browser/index.html',
    'package/tests/browser/page.mjs',
    'package/tests/contract-cases.mjs',
];

try {
    const packed = spawnSync(
        'pnpm',
        ['pack', '--pack-destination', process.platform === 'win32' ? `"${output}"` : output],
        {
            cwd: root,
            encoding: 'utf8',
            // Windows executes the package-manager shim through the shell.
            shell: process.platform === 'win32',
        },
    );
    if (packed.error !== undefined || packed.status !== 0) {
        console.error(`pnpm pack failed: ${packed.error?.message ?? packed.status}\n${packed.stdout ?? ''}\n${packed.stderr ?? ''}`);
        process.exit(1);
    }
    const tarball = fs.readdirSync(output).find((name) => name.endsWith('.tgz'));
    if (tarball === undefined) {
        console.error(`pnpm pack wrote no tarball into ${output}`);
        process.exit(1);
    }
    const listing = spawnSync('tar', ['-tzf', path.join(output, tarball)], { encoding: 'utf8' });
    if (listing.status !== 0) {
        console.error(`cannot list ${tarball}:\n${listing.stderr}`);
        process.exit(1);
    }
    const entries = new Set(listing.stdout.split('\n').map((line) => line.trim()).filter(Boolean));
    const missing = required.filter((entry) => !entries.has(entry));
    if (missing.length > 0) {
        console.error(`${tarball} is missing ${missing.join(', ')}`);
        process.exit(1);
    }
    console.log(`wasm tarball ok (${required.length} files, ${tarball})`);
} finally {
    fs.rmSync(output, { recursive: true, force: true });
}
