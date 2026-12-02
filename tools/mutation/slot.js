/**
 * Scratch environments ("slots") in which the conformance harness runs against a copy of the
 * `svelte` package.
 *
 *   <work>/snapshot/            package.json + tests/ of this repository (without tests/.output),
 *                               copied once so that the suite does not change during a run
 *   <work>/slots/<name>/
 *     package.json, tests/      clone of the snapshot (the harness resolves `#harness` and writes
 *                               tests/.output here)
 *     node_modules/svelte/      real copy of the reference package (the mutant is written here)
 *     node_modules/svelte/node_modules/<dep> -> the dependencies of the reference package
 *     node_modules/<other>      -> this repository's node_modules/<other> (jsdom, ...)
 *
 * The adapter tests/adapters/mutant.js of a slot resolves `svelte` to the slot's copy.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';

export const REPO_ROOT = path.resolve(path.dirname(new URL(import.meta.url).pathname), '../..');
export const REFERENCE_PKG = fs.realpathSync(path.join(REPO_ROOT, 'node_modules/svelte'));

/**
 * Copies a directory, using copy-on-write clones where the file system supports them.
 * @param {string} from
 * @param {string} to
 */
function copy_dir(from, to) {
	fs.mkdirSync(path.dirname(to), { recursive: true });
	try {
		execFileSync('cp', ['-cR', from, to], { stdio: 'ignore' });
	} catch {
		fs.cpSync(from, to, { recursive: true });
	}
}

/**
 * Creates the snapshot of the suite if it does not exist.
 * @param {string} work
 * @param {boolean} refresh
 */
export function ensureSnapshot(work, refresh = false) {
	const snap = path.join(work, 'snapshot');
	if (refresh) fs.rmSync(snap, { recursive: true, force: true });
	if (fs.existsSync(path.join(snap, 'tests'))) return snap;
	fs.mkdirSync(snap, { recursive: true });
	fs.copyFileSync(path.join(REPO_ROOT, 'package.json'), path.join(snap, 'package.json'));
	fs.cpSync(path.join(REPO_ROOT, 'tests'), path.join(snap, 'tests'), {
		recursive: true,
		filter: (src) => path.basename(src) !== '.output'
	});
	fs.writeFileSync(path.join(snap, 'snapshot.json'), JSON.stringify({ created: new Date().toISOString() }));
	return snap;
}

/**
 * Creates (or reuses) a slot.
 * @param {string} work
 * @param {string} name
 * @returns {{ dir: string, pkg: string, adapter: string, worker: string }}
 */
export function ensureSlot(work, name) {
	const dir = path.join(work, 'slots', name);
	const pkg = path.join(dir, 'node_modules', 'svelte');
	const info = {
		dir,
		pkg,
		adapter: path.join(dir, 'tests', 'adapters', 'mutant.js'),
		worker: path.join(dir, 'tests', 'harness', 'worker.js')
	};
	if (fs.existsSync(path.join(dir, '.ready'))) return info;

	fs.rmSync(dir, { recursive: true, force: true });
	const snap = path.join(work, 'snapshot');
	fs.mkdirSync(dir, { recursive: true });
	fs.copyFileSync(path.join(snap, 'package.json'), path.join(dir, 'package.json'));
	copy_dir(path.join(snap, 'tests'), path.join(dir, 'tests'));

	const nm = path.join(dir, 'node_modules');
	fs.mkdirSync(nm, { recursive: true });
	for (const entry of fs.readdirSync(path.join(REPO_ROOT, 'node_modules'))) {
		if (entry === 'svelte' || entry.startsWith('.')) continue;
		fs.symlinkSync(path.join(REPO_ROOT, 'node_modules', entry), path.join(nm, entry));
	}
	copy_dir(REFERENCE_PKG, pkg);
	const deps_from = path.dirname(REFERENCE_PKG); // .pnpm/svelte@x/node_modules
	const deps_to = path.join(pkg, 'node_modules');
	fs.rmSync(deps_to, { recursive: true, force: true });
	fs.mkdirSync(deps_to, { recursive: true });
	for (const entry of fs.readdirSync(deps_from)) {
		if (entry === 'svelte' || entry.startsWith('.')) continue;
		fs.symlinkSync(fs.realpathSync(path.join(deps_from, entry)), path.join(deps_to, entry));
	}
	fs.writeFileSync(path.join(dir, '.ready'), '');
	return info;
}

/**
 * Lists the `.js` modules of the reference package under src/, relative to the package root.
 * @returns {string[]}
 */
export function listPackageModules() {
	/** @type {string[]} */
	const out = [];
	/** @param {string} rel */
	const walk = (rel) => {
		for (const e of fs.readdirSync(path.join(REFERENCE_PKG, rel), { withFileTypes: true })) {
			const r = `${rel}/${e.name}`;
			if (e.isDirectory()) walk(r);
			else if (e.name.endsWith('.js')) out.push(r);
		}
	};
	walk('src');
	return out.sort();
}
