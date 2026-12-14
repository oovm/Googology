// wasm-pack writes `pkg/.gitignore` with `*`. npm and pnpm honour that file when
// packing, which silently drops the wasm payload from the tarball. The
// repository root already ignores the generated `pkg` directory, so the marker
// is removed here; packing also fails loudly when the build is missing.
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const pkg = path.join(root, 'pkg');

if (!fs.existsSync(pkg)) {
    throw new Error(`missing ${pkg}: run \`pnpm --filter @sxo/googology-unknown-wasm32 run build\` first`);
}
const payload = fs.readdirSync(pkg).filter((name) => name.endsWith('_bg.wasm'));
if (payload.length !== 1) {
    throw new Error(`expected exactly one *_bg.wasm in ${pkg}, found ${payload.length}`);
}
fs.rmSync(path.join(pkg, '.gitignore'), { force: true });
