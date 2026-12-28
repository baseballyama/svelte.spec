#!/usr/bin/env node
/**
 * Checks that every directory of tests generated from the Lean models (tests/suite/90-formal-*,
 * Annex D) is what its generator writes today with the built executable
 * (formal/lean/.lake/build/bin/svelte-model). Run after `lake build`.
 *
 *   node tools/check-lean-tests.js [--only name,name]
 *
 * Generators with a `--check` option are run with it; the others write into a temporary
 * directory, which is compared file by file with the directory in the suite. Exit status 1 if a
 * generated test is missing, extra or different.
 *
 * The output of a generator can depend on more than the model: tools/gen-lean-static-codes-tests.js
 * takes the requirement ids of a test from the requirements of spec/, the catalogue of Annex C and the
 * hand-written tests of tests/suite that expect the code. A change there while this script runs, or after
 * the tests were generated, shows as "out of date"; run the generator again.
 * A generator must not skip a random component because the model took too long: on a busy machine it then
 * writes other tests, and the difference is gone in the next run (tools/lean-packages/lib/exec-model.js).
 *
 * Besides the table below, every file tools/lean-packages/<key>.js is a generator, found without
 * being listed anywhere: it writes tests/suite/90-formal-pkg-<key>, and with `--check` it writes
 * nothing and exits with a status other than 0 if a file of that directory is missing, extra or
 * different (see formal/lean/README.md). Its name for `--only` is pkg-<key>. A generator without
 * its directory, and a directory 90-formal-pkg-* without its generator, are errors.
 */
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const SUITE = path.join(ROOT, 'tests/suite');

// some generators start `lake`: the toolchain of `.tools/elan` is used if there is one
const env = { ...process.env };
const elan = path.join(ROOT, '.tools/elan');
if (fs.existsSync(path.join(elan, 'bin/lake'))) {
	env.ELAN_HOME = elan;
	env.PATH = `${path.join(elan, 'bin')}:${env.PATH}`;
}

/** name: [generator arguments, suite directory or null when the generator has `--check`] */
const GENERATORS = {
	syntax: [['tools/lean-syntax/gen-tests.js', '--check'], null],
	static: [['tools/gen-lean-static-tests.js', '--exe'], '90-formal-static'],
	render: [['tools/gen-lean-tests.js', '--check'], null],
	ssr: [['tools/gen-lean-ssr-tests.js', '--check'], null],
	async: [['tools/gen-lean-async-tests.js'], '90-formal-async'],
	style: [['tools/gen-lean-style-tests.js', '--check'], null],
	stdlib: [['tools/gen-lean-stdlib-tests.js'], '90-formal-stdlib'],
	legacy: [['tools/gen-lean-legacy-tests.js'], '90-formal-legacy'],
	elements: [['tools/gen-lean-elements-tests.js', '--check'], null],
	'render-motion': [['tools/gen-lean-render-motion-tests.js', '--check'], null],
	'elements-full': [['tools/gen-lean-elements-full-tests.js', '--check'], null],
	'reactivity-values': [['tools/gen-lean-values-tests.js'], '90-formal-reactivity-values'],
	'static-a11y': [['tools/gen-lean-a11y-tests.js'], '90-formal-static-a11y'],
	'render-bindings-events': [['tools/gen-lean-render-bindings-events-tests.js'], '90-formal-render-bindings-events'],
	'ssr-full': [['tools/gen-lean-ssr-full-tests.js', '--check'], null],
	'render-components': [['tools/gen-lean-components-tests.js', '--check'], null],
	'style-full': [['tools/gen-lean-style-full-tests.js', '--check'], null],
	'async-full': [['tools/gen-lean-async-full-tests.js'], '90-formal-async-full'],
	'static-codes': [['tools/gen-lean-static-codes-tests.js'], '90-formal-static-codes'],
	'legacy-full': [['tools/gen-lean-legacy-full-tests.js'], '90-formal-legacy-full'],
	'syntax-full': [['tools/lean-syntax/gen-full-tests.js', '--check'], null],
	'stdlib-full': [['tools/gen-lean-stdlib-full-tests.js'], '90-formal-stdlib-full'],
	'style-ext': [['tools/gen-lean-style-ext-tests.js', '--check'], null],
	'elements-ext': [['tools/gen-lean-elements-ext-tests.js', '--check'], null],
	'stdlib-ext': [['tools/gen-lean-stdlib-ext-tests.js', '--check'], null],
	'legacy-ext': [['tools/gen-lean-legacy-ext-tests.js', '--check'], null],
	'ssr-renderer-ext': [['tools/gen-lean-ssr-renderer-ext-tests.js', '--lib', 'ssr'], '90-formal-ssr-renderer-ext'],
	'elements-renderer-ext': [['tools/gen-lean-ssr-renderer-ext-tests.js', '--lib', 'elements'], '90-formal-elements-renderer-ext'],
	'render-bindings-events-ext': [['tools/gen-lean-render-bindings-events-ext-tests.js'], '90-formal-render-bindings-events-ext'],
	'render-integration': [['tools/gen-lean-render-integration-tests.js'], '90-formal-render-integration'],
	'async-ext': [['tools/gen-lean-async-ext-tests.js'], '90-formal-async-ext'],
	'reactivity-state-ext': [['tools/gen-lean-state-ext-tests.js'], '90-formal-reactivity-state-ext'],
	'static-es': [['tools/gen-lean-static-es-tests.js'], '90-formal-static-es'],
	'reactivity-machine': [['tools/gen-lean-machine-tests.js'], '90-formal-reactivity-machine'],
	'render-motion-units': [['tools/gen-lean-render-motion-units-tests.js', '--check'], null],
	'render-unify': [['tools/gen-lean-render-unify-tests.js', '--check'], null],
	'static-int': [['tools/gen-lean-static-int-tests.js'], '90-formal-static-int'],
	'syntax-int': [['tools/lean-syntax/gen-int-tests.js', '--check'], null],
	'reactivity-machine-unify': [['tools/gen-lean-machine-unify-tests.js'], '90-formal-reactivity-machine-unify'],
	'style-int': [['tools/gen-lean-style-int-tests.js', '--check'], null],
	'ssr-int': [['tools/gen-lean-ssr-int-tests.js'], '90-formal-ssr-int'],
	'reactivity-state-int': [['tools/gen-lean-state-int-tests.js'], '90-formal-reactivity-state-int'],
	'render-bindings-events-int': [['tools/gen-lean-render-bindings-events-int-tests.js'], '90-formal-render-bindings-events-int'],
	'async-int': [['tools/gen-lean-async-int-tests.js'], '90-formal-async-int'],
	'elements-ce-int': [['tools/gen-lean-elements-ce-int-tests.js', '--check'], null],
	'legacy-el-int': [['tools/gen-lean-legacy-el-int-tests.js', '--check'], null],
	'render-motion-int': [['tools/gen-lean-render-motion-int-tests.js', '--check'], null],
	'static-rows': [['tools/gen-lean-static-rows-tests.js'], '90-formal-static-rows'],
	'style-named': [['tools/gen-lean-style-named-tests.js', '--check'], null],
	'ssr-hydser': [['tools/gen-lean-ssr-hydser-tests.js'], '90-formal-ssr-hydser'],
	'reactivity-rows-04-06': [['tools/gen-lean-rows46-tests.js'], '90-formal-reactivity-rows-04-06'],
	'stdlib-r20': [['tools/gen-lean-stdlib-r20-tests.js', '--check'], null],
	'legacy-rb': [['tools/gen-lean-legacy-rb-tests.js', '--check'], null],
	'elements-r19': [['tools/gen-lean-elements-r19-tests.js', '--check'], null],
	'render-motion-live': [['tools/gen-lean-render-motion-live-tests.js', '--check'], null],
	'reactivity-machine-sim': [['tools/gen-lean-machine-sim-tests.js'], '90-formal-reactivity-machine-sim'],
	'elements-rmount': [['tools/gen-lean-elements-rmount-tests.js'], '90-formal-elements-rmount'],
	'render-link': [['tools/gen-lean-render-link-tests.js'], '90-formal-render-link'],
	'render-rows-1112': [['tools/gen-lean-render-rows-1112-tests.js'], '90-formal-render-rows-1112'],
	'async-row08': [['tools/gen-lean-async-row08-tests.js'], '90-formal-async-row08'],
	'legacy-r1920b': [['tools/gen-lean-legacy-r1920b-tests.js', '--check'], null],
	'reactivity-rows-04-06-gaps': [['tools/gen-lean-rows46-gap-tests.js'], '90-formal-reactivity-rows-04-06-gaps'],
	'elements-r1920b': [['tools/gen-lean-elements-r1920b-tests.js', '--check'], null],
	'render-rows-11-12': [['tools/gen-lean-render-rows-11-12-tests.js'], '90-formal-render-rows-11-12'],
	'async-row08b': [['tools/gen-lean-async-row08b-tests.js'], '90-formal-async-row08b'],
	'style-slots': [['tools/gen-lean-style-slots-tests.js', '--check'], null],
	'render-rows-10-14-15-16': [['tools/gen-lean-render-rows-1016-tests.js'], '90-formal-render-rows-10-14-15-16'],
	'static-unified': [['tools/gen-lean-static-unified-tests.js'], '90-formal-static-unified'],
	'render-rows-091321': [['tools/gen-lean-render-rows-091321-tests.js', '--check'], null],
	'reactivity-rows-05-07': [['tools/gen-lean-rows0507-tests.js'], '90-formal-reactivity-rows-05-07'],
	'style-root': [['tools/gen-lean-style-root-tests.js', '--check'], null],
	'elements-blocks': [['tools/gen-lean-elements-blocks-tests.js'], '90-formal-elements-blocks'],
	'stdlib-r1920b': [['tools/gen-lean-stdlib-r1920b-tests.js', '--check'], null],
	'reactivity-rows-04-06-fin': [['tools/gen-lean-rows46-fin-tests.js'], '90-formal-reactivity-rows-04-06-fin'],
	'render-rows-11-12-thr': [['tools/gen-lean-render-rows-11-12-thr-tests.js'], '90-formal-render-rows-11-12-thr'],
	'reactivity-rows-05-07-once': [['tools/gen-lean-rows0507-once-tests.js'], '90-formal-reactivity-rows-05-07-once'],
	'async-row08-handle': [['tools/gen-lean-async-row08-handle-tests.js'], '90-formal-async-row08-handle'],
	'style-row17': [['tools/gen-lean-style-row17-tests.js', '--check'], null],
	'render-rows-1016w': [['tools/gen-lean-render-rows-1016w-tests.js'], '90-formal-render-rows-1016w'],
	'ssr-rows-18-22': [['tools/gen-lean-ssr-rows1822-tests.js'], '90-formal-ssr-rows-18-22'],
	'elements-opts': [['tools/gen-lean-elements-opts-tests.js', '--check'], null],
	'render-options': [['tools/gen-lean-render-options-tests.js', '--check'], null],
	'render-rows-09-13-21': [['tools/gen-lean-render-rows-09-13-21-tests.js', '--check'], null],
	'stdlib-react': [['tools/gen-lean-stdlib-react-tests.js', '--check'], null],
	'runtime-catalogue': [['tools/check-runtime-catalogue.js', '--check'], null]
};

const PACKAGES = path.join(ROOT, 'tools/lean-packages');
const PACKAGE_DIR = '90-formal-pkg-';
/** Suite directories of packages, by name: every generator must have written its own. */
const packageDirs = new Map();
/** @type {string[]} */
const packageErrors = [];
for (const e of fs.existsSync(PACKAGES) ? fs.readdirSync(PACKAGES, { withFileTypes: true }) : []) {
	if (!e.isFile() || !e.name.endsWith('.js')) continue;
	const key = e.name.slice(0, -3);
	if (!/^[a-z0-9]+(-[a-z0-9]+)*$/.test(key)) {
		packageErrors.push(`tools/lean-packages/${e.name}: the key must consist of lower-case letters, digits and single hyphens`);
		continue;
	}
	GENERATORS[`pkg-${key}`] = [[`tools/lean-packages/${e.name}`, '--check'], null];
	packageDirs.set(`pkg-${key}`, PACKAGE_DIR + key);
}
for (const d of fs.readdirSync(SUITE)) {
	if (d.startsWith(PACKAGE_DIR) && ![...packageDirs.values()].includes(d)) {
		packageErrors.push(`tests/suite/${d}: no generator tools/lean-packages/${d.slice(PACKAGE_DIR.length)}.js`);
	}
}

/** @param {string} dir @returns {string[]} */
function files(dir) {
	const out = [];
	const walk = (rel) => {
		for (const e of fs.readdirSync(path.join(dir, rel), { withFileTypes: true })) {
			const r = rel ? `${rel}/${e.name}` : e.name;
			if (e.isDirectory()) walk(r);
			else out.push(r);
		}
	};
	walk('');
	return out.sort();
}

const onlyIdx = process.argv.indexOf('--only');
const only = onlyIdx >= 0 ? process.argv[onlyIdx + 1].split(',') : Object.keys(GENERATORS);
/** The time limit of a generator, and how often one that exceeds it is run. */
const MINUTES = 10;
const ATTEMPTS = 3;
let failed = 0;
for (const e of packageErrors) {
	failed++;
	console.log(`packages: ${e}`);
}
for (const name of only) {
	const [args, dir] = GENERATORS[name] ?? [];
	if (!args) {
		console.error(`unknown generator ${name}`);
		process.exit(2);
	}
	const t0 = Date.now();
	const tmp = dir ? fs.mkdtempSync(path.join(os.tmpdir(), `lean-${name}-`)) : null;
	// Rarely (about 1 of 1000 calls, seen on macOS with node 26) `spawnSync` with piped input waits for
	// svelte-model forever. Only a run that was stopped for its time is repeated; a difference never is.
	let res;
	for (let attempt = 1; attempt <= ATTEMPTS; attempt++) {
		if (tmp) for (const f of fs.readdirSync(tmp)) fs.rmSync(path.join(tmp, f), { recursive: true, force: true });
		res = spawnSync(process.execPath, [...args, ...(tmp ? ['--out', tmp] : [])], { cwd: ROOT, env, encoding: 'utf8', maxBuffer: 1 << 28, timeout: MINUTES * 60_000, killSignal: 'SIGKILL' });
		if (res.error?.code !== 'ETIMEDOUT') break;
		console.log(`${name}: attempt ${attempt} of ${ATTEMPTS} did not finish within ${MINUTES} minutes`);
	}
	let problems = [];
	if (res.status !== 0) problems.push(`generator ${res.error?.code === 'ETIMEDOUT' ? `did not finish within ${MINUTES} minutes` : `exited with ${res.status}`}\n${res.stdout.slice(-2000)}${res.stderr.slice(-2000)}`);
	else if (tmp) {
		const want = files(tmp);
		const have = files(path.join(SUITE, dir));
		for (const f of want) {
			const p = path.join(SUITE, dir, f);
			if (!fs.existsSync(p)) problems.push(`missing ${dir}/${f}`);
			else if (fs.readFileSync(p, 'utf8') !== fs.readFileSync(path.join(tmp, f), 'utf8')) problems.push(`differs ${dir}/${f}`);
		}
		for (const f of have) if (!want.includes(f)) problems.push(`extra ${dir}/${f}`);
	}
	const own = packageDirs.get(name);
	if (own && !(fs.existsSync(path.join(SUITE, own)) && files(path.join(SUITE, own)).length)) {
		problems.push(`no tests in tests/suite/${own}`);
	}
	if (tmp) fs.rmSync(tmp, { recursive: true, force: true });
	const secs = ((Date.now() - t0) / 1000).toFixed(1);
	if (problems.length) {
		failed++;
		console.log(`${name}: OUT OF DATE (${secs}s)`);
		for (const p of problems.slice(0, 20)) console.log(`  ${p}`);
		if (problems.length > 20) console.log(`  ... ${problems.length - 20} more`);
	} else console.log(`${name}: up to date (${secs}s)`);
}
console.log(failed ? `${failed} out of date` : `${only.length} generators up to date`);
process.exit(failed ? 1 : 0);
