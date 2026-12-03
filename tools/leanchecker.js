#!/usr/bin/env node
/**
 * Re-checks every declaration of the Lean project of Annex D (formal/lean) with the kernel
 * checker bundled with the toolchain, `leanchecker`. Run after `lake build`.
 *
 *   node tools/leanchecker.js
 *
 * `lake env leanchecker` without arguments checks only the modules whose name starts with the
 * package's name (`SvelteReactivity`), and `leanchecker` on several modules at once can stop with
 * a segmentation fault while it loads their imports (Lean 4.36.0 on macOS). This script instead
 * runs `lake env leanchecker --fresh Main`: it replays, into a fresh environment, every
 * declaration that the executable's root module `Main` depends on, from the Lean core library to
 * every module of the eleven libraries. It first checks, from the `import` lines, that every
 * module of every library is in the import closure of `Main`, so that nothing is left out.
 * Exit status 1 if a module is not in the closure or the check fails.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const LEAN = path.join(ROOT, 'formal/lean');
const LIBS = ['SvelteReactivity', 'SvelteCore', 'SvelteSyntax', 'SvelteStatic', 'SvelteRender', 'SvelteSSR', 'SvelteAsync', 'SvelteStyle', 'SvelteStdlib', 'SvelteLegacy', 'SvelteElements'];

const env = { ...process.env };
const elan = path.join(ROOT, '.tools/elan');
if (fs.existsSync(path.join(elan, 'bin/lake'))) {
	env.ELAN_HOME = elan;
	env.PATH = `${path.join(elan, 'bin')}:${env.PATH}`;
}

/** @param {string} mod */
const fileOf = (mod) => path.join(LEAN, mod.replaceAll('.', '/') + '.lean');

// every module of every library: the root module and the files under its directory
const all = [];
for (const lib of LIBS) {
	all.push(lib);
	const walk = (rel) => {
		for (const e of fs.readdirSync(path.join(LEAN, rel), { withFileTypes: true })) {
			const r = `${rel}/${e.name}`;
			if (e.isDirectory()) walk(r);
			else if (e.name.endsWith('.lean')) all.push(r.slice(0, -5).replaceAll('/', '.'));
		}
	};
	walk(lib);
}

// the import closure of Main, within the project
const closure = new Set();
const todo = ['Main'];
while (todo.length) {
	const m = todo.pop();
	if (closure.has(m)) continue;
	closure.add(m);
	const f = fileOf(m);
	if (!fs.existsSync(f)) continue;
	for (const line of fs.readFileSync(f, 'utf8').split('\n')) {
		const im = /^\s*(?:public\s+)?import\s+([\w.]+)\s*$/.exec(line);
		if (im && fs.existsSync(fileOf(im[1]))) todo.push(im[1]);
	}
}
const missing = all.filter((m) => !closure.has(m));
if (missing.length) {
	console.log(`modules not in the import closure of Main (not checked): ${missing.join(', ')}`);
	process.exit(1);
}

const t0 = Date.now();
const r = spawnSync('lake', ['env', 'leanchecker', '--fresh', 'Main'], { cwd: LEAN, env, encoding: 'utf8', maxBuffer: 1 << 26 });
const secs = ((Date.now() - t0) / 1000).toFixed(1);
const out = (r.stdout + r.stderr).trim();
if (out) console.log(out);
console.log(`leanchecker --fresh Main: ${r.status === 0 ? 'ok' : 'FAILED (' + (r.status ?? r.signal) + ')'}; ${all.length} modules of ${LIBS.length} libraries in the closure (${secs}s)`);
process.exit(r.status === 0 ? 0 : 1);
