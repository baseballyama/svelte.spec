// Collects every normative `grammar` fenced block from spec/**/*.md.
//
// A block is informative (skipped) when the closest non-blank line before its
// opening fence is `<!-- grammar: informative -->`.

import fs from 'node:fs';
import path from 'node:path';
import { parseGrammarBlock } from './parse-notation.js';
/** @typedef {import('./parse-notation.js').GrammarSyntaxError} GrammarSyntaxError */

/**
 * @typedef {{ file: string, line: number, text: string, informative: boolean }} GrammarBlock
 * @typedef {import('./parse-notation.js').Production} Production
 */

/**
 * @param {string} dir
 * @returns {string[]} markdown files under dir, sorted for deterministic output
 */
export function listMarkdown(dir) {
	/** @type {string[]} */
	const out = [];
	if (!fs.existsSync(dir)) return out;
	/** @param {string} d */
	const walk = (d) => {
		for (const entry of fs.readdirSync(d, { withFileTypes: true }).sort((a, b) => (a.name < b.name ? -1 : 1))) {
			if (entry.name.startsWith('.') || entry.name === 'node_modules') continue;
			const full = path.join(d, entry.name);
			if (entry.isDirectory()) walk(full);
			else if (entry.name.endsWith('.md')) out.push(full);
		}
	};
	walk(dir);
	return out;
}

const INFORMATIVE = /^\s*<!--\s*grammar:\s*informative\s*-->\s*$/;
const FENCE_OPEN = /^(\s{0,3})(`{3,}|~{3,})\s*([A-Za-z0-9_-]*)(.*)$/;

/**
 * Find all `grammar` blocks in a markdown source.
 * @param {string} source
 * @param {string} file
 * @returns {GrammarBlock[]}
 */
export function findGrammarBlocks(source, file) {
	const lines = source.split(/\r?\n/);
	/** @type {GrammarBlock[]} */
	const blocks = [];

	for (let i = 0; i < lines.length; i++) {
		const m = FENCE_OPEN.exec(lines[i]);
		if (!m) continue;
		const fence = m[2];
		const lang = m[3];
		// find the closing fence
		let j = i + 1;
		const close = new RegExp(`^\\s{0,3}${fence[0] === '`' ? '`' : '~'}{${fence.length},}\\s*$`);
		while (j < lines.length && !close.test(lines[j])) j++;

		if (lang === 'grammar') {
			let k = i - 1;
			while (k >= 0 && lines[k].trim() === '') k--;
			const informative = k >= 0 && INFORMATIVE.test(lines[k]);
			blocks.push({
				file,
				line: i + 2, // first content line, 1-based
				text: lines.slice(i + 1, j).join('\n'),
				informative
			});
		}
		i = j; // skip the block body (also for non-grammar fences)
	}

	return blocks;
}

/**
 * Extract and parse every normative grammar block under specDir.
 * Syntax errors are collected, not thrown.
 * @param {string} specDir
 * @param {{ relativeTo?: string }} [opts]
 */
export function extractGrammar(specDir, opts = {}) {
	const relativeTo = opts.relativeTo ?? process.cwd();
	/** @type {GrammarBlock[]} */
	const blocks = [];
	let informative = 0;
	for (const file of listMarkdown(specDir)) {
		const rel = path.relative(relativeTo, file) || file;
		for (const block of findGrammarBlocks(fs.readFileSync(file, 'utf8'), rel)) {
			if (block.informative) informative++;
			else blocks.push(block);
		}
	}

	/** @type {Production[]} */
	const productions = [];
	/** @type {GrammarSyntaxError[]} */
	const errors = [];

	for (const block of blocks) {
		productions.push(...parseGrammarBlock(block.text, block.file, block.line, errors));
	}

	return { blocks, informative, productions, errors };
}

// CLI: node grammar/extract.js [specDir] — print the combined grammar
if (import.meta.url === `file://${process.argv[1]}`) {
	const dir = process.argv[2] ?? path.join(import.meta.dirname, '..', 'spec');
	const { productions, errors } = extractGrammar(dir);
	for (const e of errors) console.error(e.message);
	for (const p of productions) console.log(`${p.source}    // ${p.loc.file}:${p.loc.line}`);
	process.exit(errors.length ? 1 : 0);
}
