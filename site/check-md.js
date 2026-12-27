// Compile spec markdown files the way the site does (mdsvex + the spec plugin, then the
// rsvelte compiler) without running a full build. Usage: node tools/check-md.js [paths...]
// Paths are files or directories under spec/; default is all of spec/.
import fs from 'node:fs';
import path from 'node:path';
import process from 'node:process';
import { compile_async } from 'mdsvex/compile';
import { compile } from '@rsvelte/rsvelte/compiler';
import { spec_markdown } from './src/lib/markdown/plugin.js';

const root = path.resolve(import.meta.dirname, '..');
const args = process.argv.slice(2);
const inputs = args.length ? args : ['spec'];

/** @param {string} p @returns {string[]} */
function collect(p) {
	const abs = path.resolve(root, p);
	if (!fs.existsSync(abs)) {
		console.error(`not found: ${p}`);
		process.exitCode = 1;
		return [];
	}
	if (fs.statSync(abs).isDirectory()) {
		return fs
			.readdirSync(abs)
			.sort()
			.flatMap((f) => collect(path.join(abs, f)));
	}
	return abs.endsWith('.md') ? [abs] : [];
}

const files = inputs.flatMap(collect);
let failed = 0;
const origWarn = console.warn;
for (const file of files) {
	const rel = path.relative(root, file);
	const warnings = [];
	console.warn = (...a) => warnings.push(a.join(' '));
	try {
		const source = fs.readFileSync(file, 'utf8');
		const md = await compile_async(source, {
			plugins: [spec_markdown()],
			highlight: false,
			filename: file
		});
		for (const w of md.warnings ?? []) warnings.push(`${w.code}: ${w.message ?? ''}`);
		const out = compile(md.code, { filename: file.replace(/\.md$/, '.svelte'), generate: 'server' });
		for (const w of out.warnings) {
			if (w.code.startsWith('a11y_')) continue;
			warnings.push(`svelte ${w.code}: ${w.message}`);
		}
		console.warn = origWarn;
		if (warnings.length) {
			console.log(`WARN ${rel}`);
			for (const w of warnings) console.log(`  ${w}`);
		} else {
			console.log(`ok   ${rel}`);
		}
	} catch (e) {
		console.warn = origWarn;
		failed++;
		console.log(`FAIL ${rel}`);
		console.log(`  ${/** @type {Error} */ (e).message}`);
		for (const w of warnings) console.log(`  ${w}`);
	}
}
console.warn = origWarn;
console.log(`\n${files.length} files, ${failed} failed`);
if (failed) process.exitCode = 1;
