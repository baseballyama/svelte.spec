#!/usr/bin/env node
// Self-test of the external nonterminal implementations against the reference
// parser: for every corpus file the reference accepts (other than the files of
// reference-defects.json), every place where the
// reference read an expression / pattern / snippet signature / declaration /
// script / style sheet is located in the reference AST, the corresponding
// external is run at that position, and its end must agree with the AST.
//
//   node grammar/test-externals.js [--filter SUBSTRING] [--verbose]

import fs from 'node:fs';
import path from 'node:path';
import { parseArgs } from 'node:util';
import { externals, preprocess, isWhitespace } from './externals.js';
import { listCorpus, loadReferenceDefects, referenceParse, snippetAt, repoRoot } from './differential.js';
import { compiler } from './reference.js';

const { values } = parseArgs({
	options: { filter: { type: 'string' }, verbose: { type: 'boolean', default: false } }
});

/** @param {string} s @param {number} i */
const ws = (s, i) => {
	while (i < s.length && isWhitespace(s.charCodeAt(i))) i++;
	return i;
};

// a file on which the reference is defective has a reference AST that the externals must not follow
const defects = loadReferenceDefects();
const files = listCorpus({ filter: values.filter }).filter((f) => !defects.has(path.relative(repoRoot, f)));
/** @type {Map<string, number>} */
const checks = new Map();
/** @type {Array<{ file: string, what: string, detail: string, snippet: string }>} */
const failures = [];

for (const file of files) {
	const source = fs.readFileSync(file, 'utf8');
	if (!referenceParse(source).ok) continue;
	const ast = /** @type {any} */ (compiler.parse(source, { modern: true }));
	const pre = preprocess(source);
	const text = pre.text;
	/** @type {import('./externals.js').ExternalContext} */
	const ctx = { source: text, ts: pre.ts, lfOnly: pre.lfOnly, error: null };
	const rel = path.relative(repoRoot, file);

	/**
	 * @param {string} what
	 * @param {string} ext
	 * @param {number} at
	 * @param {(end: number) => boolean} ok
	 * @param {string} expectation
	 */
	const check = (what, ext, at, ok, expectation) => {
		checks.set(what, (checks.get(what) ?? 0) + 1);
		ctx.error = null;
		const end = externals[ext].match(ctx, at);
		if (end < 0 || !ok(end)) {
			failures.push({
				file: rel,
				what,
				detail: `@${ext} at ${at} returned ${end}${ctx.error ? ` (${ctx.error})` : ''}; expected ${expectation}`,
				snippet: snippetAt(text, at)
			});
		}
	};

	/** expression read at `at`, followed by optional white space and `}` at `close` */
	const exprThenBrace = (/** @type {string} */ what, /** @type {number} */ at, /** @type {number} */ close) =>
		check(what, 'Expression', at, (e) => ws(text, e) === close && text[close] === '}', `'}' at ${close}`);

	/** @param {any} p */
	const patternEnd = (p) => p.typeAnnotation?.end ?? p.end;

	/** after `{`, white space, and the keyword */
	const afterKeyword = (/** @type {number} */ start, /** @type {string} */ kw) => {
		const k = ws(text, start + 1);
		if (!text.startsWith(kw, k)) throw new Error(`${rel}: expected ${kw} at ${k}`);
		return k + kw.length;
	};

	/** @param {any} node @param {any} parent */
	const visit = (node, parent) => {
		if (!node || typeof node !== 'object') return;
		if (Array.isArray(node)) {
			for (const n of node) visit(n, parent);
			return;
		}
		if (typeof node.type !== 'string') return;
		switch (node.type) {
			case 'ExpressionTag':
				if (text[node.start] === '{') exprThenBrace('ExpressionTag', node.start + 1, node.end - 1);
				break;
			case 'HtmlTag':
			case 'RenderTag': {
				const kw = node.type === 'HtmlTag' ? '@html' : '@render';
				exprThenBrace(node.type, afterKeyword(node.start, kw), node.end - 1);
				break;
			}
			case 'AttachTag':
				exprThenBrace('AttachTag', afterKeyword(node.start, '@attach'), node.end - 1);
				break;
			case 'SpreadAttribute':
				exprThenBrace('SpreadAttribute', afterKeyword(node.start, '...'), node.end - 1);
				break;
			case 'KeyBlock':
				check('KeyBlock', 'Expression', afterKeyword(node.start, '#key'), (e) => text[ws(text, e)] === '}', "'}'");
				break;
			case 'IfBlock': {
				const at = node.elseif ? afterKeyword(node.start, ':else') : afterKeyword(node.start, '#if');
				const at2 = node.elseif ? ws(text, at) + 2 : at;
				check('IfBlock', 'Expression', at2, (e) => text[ws(text, e)] === '}', "'}'");
				break;
			}
			case 'AwaitBlock': {
				const at = afterKeyword(node.start, '#await');
				check('AwaitBlock', 'Expression', at, (e) => /^(\}|then\b|catch\b)/.test(text.slice(ws(text, e))), "'}', then or catch");
				for (const key of ['value', 'error']) {
					const p = node[key];
					if (p) check(`AwaitBlock.${key}`, 'Pattern', p.start, (e) => e === patternEnd(p), `end ${patternEnd(p)}`);
				}
				break;
			}
			case 'EachBlock': {
				const at = afterKeyword(node.start, '#each');
				if (node.context) {
					check('EachBlock', 'EachBlockExpression', at, (e) => text.startsWith('as', ws(text, e)), "'as'");
					const c = node.context;
					check('EachBlock.context', 'Pattern', c.start, (e) => e === patternEnd(c), `end ${patternEnd(c)}`);
				} else {
					check('EachBlock(no as)', 'EachBlockExpression', at, (e) => e === node.expression.end, `end ${node.expression.end}`);
				}
				if (node.key) {
					check('EachBlock.key', 'Expression', node.key.start, (e) => text[ws(text, e)] === ')', "')'");
				}
				break;
			}
			case 'SnippetBlock': {
				const at = ws(text, node.expression.end);
				check('SnippetBlock', 'SnippetParameters', at, (e) => text[ws(text, e)] === '}', "'}'");
				break;
			}
			case 'ConstTag': {
				const d = node.declaration.declarations[0];
				check('ConstTag.id', 'Pattern', d.id.start, (e) => e === patternEnd(d.id), `end ${patternEnd(d.id)}`);
				const eq = ws(text, patternEnd(d.id));
				check('ConstTag.init', 'Expression', eq + 1, (e) => ws(text, e) === node.end - 1, `'}' at ${node.end - 1}`);
				break;
			}
			case 'DeclarationTag': {
				const d = node.declaration;
				check('DeclarationTag', 'LexicalDeclaration', d.start, (e) => e === d.end, `end ${d.end}`);
				break;
			}
			case 'Script':
				check('Script', 'Program', node.content.start, (e) => e === node.content.end, `end ${node.content.end}`);
				break;
			case 'StyleSheet':
				if (parent === ast) {
					check('StyleSheet', 'StyleSheet', node.content.start, (e) => e === node.content.end, `end ${node.content.end}`);
				}
				break;
		}
		for (const key of Object.keys(node)) {
			if (key === 'metadata' || key === 'loc' || key === 'parent') continue;
			const v = node[key];
			if (v && typeof v === 'object' && !['expression', 'test', 'context', 'key', 'value', 'error', 'declaration', 'content'].includes(key)) {
				visit(v, node);
			} else if (key === 'value' && v && typeof v === 'object') {
				visit(v, node); // attribute values
			} else if (key === 'expression' && v?.type === 'ExpressionTag') {
				visit(v, node);
			}
		}
	};

	visit(ast.fragment, ast);
	for (const key of ['instance', 'module', 'css']) if (ast[key]) visit(ast[key], ast);
}

// ---- hand-written cases (including negative ones) ------------------------------
/** @type {Array<[string, string, number, number, boolean?]>} external, text, at, expected end (-1: no match), ts */
const cases = [
	['Expression', '{x}', 1, 2],
	['Expression', '{ a.b.c }', 1, 7],
	['Expression', '{x /* c */ }', 1, 10],
	['Expression', '{(a, b)}', 1, 7],
	['Expression', '{x @}', 1, -1], // acorn reads the token after the expression
	['Expression', '{a + }', 1, -1],
	['Expression', '{x as any}', 1, 9, true],
	['Expression', '{x as any}', 1, 2, false],
	['EachBlockExpression', '{#each items as item}', 6, 13],
	['EachBlockExpression', '{#each items as { a = 1 }}', 6, 13, true],
	['EachBlockExpression', '{#each items as string[] as item}', 6, 25, true],
	['EachBlockExpression', '{#each items, i}', 6, 12],
	['EachBlockExpression', '{#each {length: 3}}', 6, 18],
	['Pattern', 'item}', 0, 4],
	['Pattern', 'item: string}', 0, 12, true],
	['Pattern', 'item: string}', 0, 4, false],
	['Pattern', '{ a, b = 1 }}', 0, 12],
	['Pattern', '[a, ...b], i}', 0, 9],
	['Pattern', 'class}', 0, -1],
	['Pattern', '(a)}', 0, -1],
	['Pattern', '{ a: b + 1 }}', 0, -1],
	['Pattern', '{ a /* } */ }}', 0, 13],
	['Pattern', '[a, // ]\n b]}', 0, 12],
	['Pattern', '{ a = /[}]/ }}', 0, 13],
	['Pattern', '{ a = `${"}"}` }}', 0, 16],
	['Pattern', '{ a: o.x }}', 0, -1], // an assignment target, not a binding pattern
	['Pattern', '[(a)]}', 0, -1],
	['Pattern', '{ a: o.x }}', 0, -1, true],
	['Pattern', '{ a /* } */ }: { a: number }}', 0, 28, true],
	['Pattern', '{ a: { this: b } }}', 0, 18, true],
	['Pattern', '{ a? }}', 0, -1, true],
	['Pattern', '{ a } @}', 0, 5], // the token after the pattern is not part of it
	['Pattern', '{ a', 0, -1],
	['SnippetParameters', '(a, b)}', 0, 6],
	['SnippetParameters', '()}', 0, 2],
	['SnippetParameters', '<T>(a: T)}', 0, 9, true],
	['SnippetParameters', '<T>(a: T)}', 0, -1, false],
	['SnippetParameters', '(a b)}', 0, -1],
	['SnippetParameters', '(a = ")")}', 0, 9],
	['SnippetParameters', '(a = "(")}', 0, 9],
	['SnippetParameters', '(a = `)`, b = /[)]/)}', 0, 20],
	['SnippetParameters', '(a /* ) */, // )\n b)}', 0, 20],
	['SnippetParameters', '(a, a)}', 0, -1],
	['SnippetParameters', '({ a: o.x })}', 0, -1],
	['SnippetParameters', '(a = await b)}', 0, -1],
	['SnippetParameters', '(...a)}', 0, 6],
	['SnippetParameters', '(a) @}', 0, 3],
	['SnippetParameters', '(a', 0, -1],
	['SnippetParameters', '(a?: string, b: number = 1)}', 0, 27, true],
	['SnippetParameters', '<T extends () => ")">(a: T = ")" as T)}', 0, 38, true],
	['SnippetParameters', '<T U>(a: T)}', 0, -1, true],
	['LexicalDeclaration', 'let x = 1}', 0, 9],
	['LexicalDeclaration', 'const { a } = b;}', 0, 16],
	['LexicalDeclaration', 'type}', 0, -1],
	['LexicalDeclaration', 'letter}', 0, -1],
	['LexicalDeclaration', 'var x = 1}', 0, -1],
	['LexicalDeclaration', 'type T = string}', 0, -1, true],
	['Program', 'let a = 1;</script >', 0, 10],
	['Program', 'export { b };</script>', 0, 13],
	['Program', 'let a = ;</script>', 0, -1],
	['Program', 'let a = 1;', 0, -1],
	['StyleSheet', 'p { color: red }</style>', 0, 16],
	['StyleSheet', 'p { content: "</style>" }</style>', 0, 25],
	['StyleSheet', 'this is not css</style>', 0, -1],
	['UnicodeIDStart', 'é', 0, 1],
	['UnicodeIDStart', '$', 0, -1],
	['UnicodeIDContinue', '1', 0, 1],
	['UnicodeUppercaseLetter', 'Ä', 0, 1],
	['UnicodeUppercaseLetter', 'a', 0, -1]
];
for (const [ext, src, at, expected, ts = false] of cases) {
	const what = `case ${ext}`;
	checks.set(what, (checks.get(what) ?? 0) + 1);
	const ctx = { source: src, ts, lfOnly: true, error: null };
	const end = externals[ext].match(ctx, at);
	if (end !== expected) {
		failures.push({
			file: '(hand-written case)',
			what,
			detail: `@${ext} on ${JSON.stringify(src)} at ${at}${ts ? ' [TS]' : ''} returned ${end}${ctx.error ? ` (${ctx.error})` : ''}; expected ${expected}`,
			snippet: snippetAt(src, at)
		});
	}
}

const total = [...checks.values()].reduce((a, b) => a + b, 0);
console.log(`externals self-test: ${files.length} files, ${total} reference read sites checked`);
for (const [what, count] of [...checks.entries()].sort()) console.log(`  ${String(count).padStart(6)}  ${what}`);
if (failures.length) {
	console.log(`\n${failures.length} disagreement(s):`);
	for (const f of failures.slice(0, values.verbose ? Infinity : 30)) {
		console.log(`  ${f.what}: ${f.file}\n    ${f.detail}\n${f.snippet.split('\n').map((l) => '    ' + l).join('\n')}`);
	}
	process.exit(1);
}
console.log('all external nonterminals agree with the reference parser');
