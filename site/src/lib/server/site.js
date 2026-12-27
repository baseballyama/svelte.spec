// Server-only helpers for load functions. Runs at build (prerender) time.
import fs from 'node:fs';
import path from 'node:path';
import { get_spec_index, ROOT, toc } from '../spec-index.js';

let warned = '';

export function site_data() {
	const index = get_spec_index();
	const key = index.warnings.join('\n');
	if (key && key !== warned) {
		warned = key;
		for (const w of index.warnings) console.warn(`[spec] ${w}`);
	}
	return {
		toc: toc(index),
		version: svelte_version(),
		repo: 'https://github.com/baseballyama/svelte.spec'
	};
}

/** the reference svelte version pinned in package.json */
export function svelte_version() {
	const pkg = JSON.parse(fs.readFileSync(path.join(ROOT, 'package.json'), 'utf8'));
	return String(pkg.devDependencies?.svelte ?? pkg.dependencies?.svelte ?? 'unknown').replace(/^[\^~]/, '');
}

/** @returns {string[]} */
export function chapter_slugs() {
	return get_spec_index().chapters.map((c) => c.slug);
}

/**
 * Chapter data for a chapter page, or null.
 * @param {(c: import('../spec-index.js').ChapterEntry) => boolean} predicate
 */
export function find_chapter(predicate) {
	const index = get_spec_index();
	const i = index.chapters.findIndex(predicate);
	if (i < 0) return null;
	const at = (/** @type {number} */ j) => {
		const c = index.chapters[j];
		return c ? { slug: c.slug, number: c.number, title: c.title, annex: c.annex } : null;
	};
	return { slug: index.chapters[i].slug, prev: at(i - 1), next: at(i + 1) };
}

/**
 * Reads src/lib/generated/coverage.json if present (written by tools/coverage.js).
 * @returns {unknown}
 */
export function read_coverage() {
	const file = path.join(ROOT, 'site/src/lib/generated/coverage.json');
	if (!fs.existsSync(file)) return null;
	try {
		return JSON.parse(fs.readFileSync(file, 'utf8'));
	} catch (e) {
		console.warn(`[spec] could not parse ${file}: ${e}`);
		return null;
	}
}
