#!/usr/bin/env node
// Generates conformance tests for the compile options `namespace` and `preserveWhitespace` from the
// Lean model of client rendering run with these options (`svelte-model render-options`,
// formal/lean/SvelteRender/RowsOptionsCommand.lean; the lowering `lowerComponentCo` of
// SvelteRender/RowsOptions.lean, whose created DOM `lowerCo_preserve` and `lowerCo_namespace` of
// SvelteRender/RowsOptionsLower.lean are about; spec/93-annex-d-formal/06-render.md,
// sec-annex-d-render-rows-options).
//
//   node tools/gen-lean-render-options-tests.js [--count 10] [--seed 1] [--out DIR] [--check]
//
// Each test is compiled with the `compileOptions` of the program (every component of the test is
// compiled with them), mounts `main.svelte`, then clicks a button that assigns the state of the
// next step, and compares the canonical DOM of its `<output>` element with the model's, and the
// identity of its elements with the model's identities.
//
// * `pw-NNN`: text, comments, expression tags and elements in `p`, `div` and `pre` elements and at
//   the edges of the fragment, compiled with `preserveWhitespace: true` (options.preserve-whitespace,
//   markup.whitespace.preserve-option) or `false` (CleanFragmentNodes: markup.whitespace.trim-edges,
//   collapse-between, pre, pre-newline), and a child component whose
//   `<svelte:options preserveWhitespace={false}>` takes precedence over the compile option
//   (options.combine.element-wins). The texts are updated in place (markup.expression-tag.update).
// * `ns-NNN`: a child component compiled with `namespace: "svg"`, `"mathml"` or `"html"`, whose root
//   fragment has regular elements, `<svelte:element>`s and if blocks (options.namespace, ns.option,
//   ns.root-inferred, svelte-element.ns.option, svelte-element.ns.mathml; elements kept on update:
//   attr.runtime.update, svelte-element.tag-same, if.update.same-branch),
//   placed in an element of that namespace or in a `div`; and a child whose `<svelte:options
//   namespace="html">` takes precedence over the compile option (options.combine.element-wins).
//   `main.svelte` has `<svelte:options namespace="html" />`, so its own elements are HTML.

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const LEAN = path.join(ROOT, 'formal', 'lean');

const { values: args } = parseArgs({
	options: {
		count: { type: 'string', default: '10' },
		seed: { type: 'string', default: '1' },
		out: { type: 'string', default: path.join(ROOT, 'tests', 'suite', '90-formal-render-options') },
		model: { type: 'string', default: path.join(LEAN, '.lake', 'build', 'bin', 'svelte-model') },
		check: { type: 'boolean', default: false }
	}
});
const PER_FAMILY = Number(args.count);

function rng(a) {
	return () => {
		a |= 0;
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}
function hash(s) {
	let h = 2166136261;
	for (let i = 0; i < s.length; i++) h = Math.imul(h ^ s.charCodeAt(i), 16777619);
	return h >>> 0;
}
const pick = (r, xs) => xs[Math.floor(r() * xs.length)];
const lit = (v) => JSON.stringify(v);

// ---------------------------------------------------------------------------------------------
// Programs: an internal tree printed as Svelte source and as SvelteCore abstract syntax (the input
// of `render`, sec-annex-d-render-executable)

const SP = { start: 0, stop: 0 };
const J = (text, kind = 'expression') => ({ kind, span: SP, text });

function attrAst(a) {
	const value =
		a.v === undefined
			? 'boolean'
			: a.e
				? { expression: { expr: J(a.v), shorthand: false, span: SP } }
				: { chunks: { quote: 'double', chunks: [{ text: { raw: a.v, data: a.v, span: SP } }] } };
	return { attribute: { a: { name: a.name, nameSpan: SP, value, span: SP } } };
}
function attrSrc(a) {
	if (a.v === undefined) return ` ${a.name}`;
	return a.e ? ` ${a.name}={${a.v}}` : ` ${a.name}="${a.v}"`;
}
function elAst(form, name, attrs, kids, ending = 'endTag') {
	return { element: { e: { form, name, nameSpan: SP, attributes: attrs.map(attrAst), children: ast(kids), ending, span: SP } } };
}
function ast(nodes) {
	return nodes.map(nodeAst);
}
function nodeAst(n) {
	switch (n.t) {
		case 'text':
			return { text: { t: { raw: n.s, data: n.s, span: SP } } };
		case 'comment':
			return { comment: { c: { data: 'c', span: SP } } };
		case 'expr':
			return { expressionTag: { t: { expr: J(n.e), span: SP } } };
		case 'el':
			return elAst('regular', n.name, n.attrs ?? [], n.kids ?? []);
		case 'comp':
			return elAst('component', n.name, n.attrs ?? [], []);
		case 'options':
			return elAst('options', 'svelte:options', n.attrs, [], 'selfClosing');
		case 'dyn':
			return elAst({ special: { kind: 'element' } }, 'svelte:element', [{ name: 'this', v: n.tag, e: true }, ...(n.attrs ?? [])], [], 'selfClosing');
		case 'if':
			return { ifBlock: { b: { branches: [{ test: J(n.test), body: ast(n.kids), span: SP }], alternate: n.alt ? ast(n.alt) : null, span: SP } } };
	}
	throw new Error(n.t);
}
function src(nodes) {
	return nodes.map(nodeSrc).join('');
}
function nodeSrc(n) {
	switch (n.t) {
		case 'text':
			return n.s;
		case 'comment':
			return '<!--c-->';
		case 'expr':
			return `{${n.e}}`;
		case 'el':
			return `<${n.name}${(n.attrs ?? []).map(attrSrc).join('')}>${src(n.kids ?? [])}</${n.name}>`;
		case 'comp':
			return `<${n.name}${(n.attrs ?? []).map(attrSrc).join('')} />`;
		case 'options':
			return `<svelte:options${n.attrs.map(attrSrc).join('')} />`;
		case 'dyn':
			return `<svelte:element this={${n.tag}}${(n.attrs ?? []).map(attrSrc).join('')} />`;
		case 'if':
			return `{#if ${n.test}}${src(n.kids)}${n.alt ? `{:else}${src(n.alt)}` : ''}{/if}`;
	}
	throw new Error(n.t);
}

/** Adjacent text nodes are one text node of the parser (sec-tree-construction). */
function mergeTexts(kids) {
	const out = [];
	for (const k of kids) {
		const last = out.at(-1);
		if (k.t === 'text' && last?.t === 'text') out[out.length - 1] = { t: 'text', s: last.s + k.s };
		else out.push(k);
	}
	return out;
}

const X_VALUES = [1, 2, 3, 10];
function steps(r, cValues) {
	const out = [];
	let x = pick(r, X_VALUES);
	let c = pick(r, cValues);
	out.push({ x, c });
	for (let i = 0; i < 4; i++) {
		if (r() < 0.6) x = pick(r, X_VALUES);
		if (r() < 0.7) c = pick(r, cValues);
		out.push({ x, c });
	}
	return out;
}

const WS_TEXTS = [' ', '  ', '\n', '\n\t', 'a ', ' b', ' c  d ', '\nd', 'e\n '];
function wsKids(r) {
	const n = 3 + Math.floor(r() * 4);
	const kids = [];
	for (let i = 0; i < n; i++) {
		const k = r();
		if (k < 0.45) kids.push({ t: 'text', s: pick(r, WS_TEXTS) });
		else if (k < 0.6) kids.push({ t: 'comment' });
		else if (k < 0.8) kids.push({ t: 'expr', e: 'x' });
		else kids.push({ t: 'el', name: 'i', kids: [{ t: 'text', s: pick(r, [' ', 'k ', ' k']) }, { t: 'expr', e: 'x' }] });
	}
	return mergeTexts(kids);
}

// The requirements of CleanFragmentNodes that the white space of a test with preserveWhitespace
// false exercises (sec-cleanfragmentnodes): the edges of the fragment and of the parent element,
// the white space between nodes, and, in a `pre` element, the text kept as written without its
// leading line feed.
function cleanReqs(parent) {
	return [
		'sec-cleanfragmentnodes',
		'markup.whitespace.trim-edges',
		'markup.whitespace.collapse-between',
		...(parent === 'pre' ? ['markup.whitespace.pre', 'markup.whitespace.pre-newline'] : [])
	];
}

const CHILD = { t: 'comp', name: 'Child', attrs: [{ name: 'x', v: 'x', e: true }, { name: 'c', v: 'c', e: true }] };

const families = {
	pw(r) {
		const kind = pick(r, ['co-true', 'co-true', 'co-false', 'el-wins']);
		const parent = pick(r, ['p', 'div', 'pre']);
		const el = { t: 'el', name: parent, kids: mergeTexts([...(parent === 'pre' && r() < 0.5 ? [{ t: 'text', s: '\n' }] : []), ...wsKids(r)]) };
		const body = mergeTexts([{ t: 'text', s: pick(r, [' ', '\n ', ' s ']) }, el, { t: 'text', s: pick(r, [' ', ' \n', ' t ']) }]);
		if (kind === 'el-wins')
			return {
				co: { preserveWhitespace: true },
				nodes: [CHILD],
				child: [{ t: 'options', attrs: [{ name: 'preserveWhitespace', v: 'false', e: true }] }, ...body],
				req: ['options.combine.element-wins', ...cleanReqs(parent), 'markup.expression-tag.update'],
				desc: `<svelte:options preserveWhitespace={false}> takes precedence over the compile option preserveWhitespace: true (white space in a ${parent} element and at the edges)`,
				cValues: [true]
			};
		const pw = kind === 'co-true';
		return {
			co: { preserveWhitespace: pw },
			nodes: body,
			req: [
				...(pw ? ['options.preserve-whitespace', 'markup.whitespace.preserve-option', ...(parent === 'pre' ? ['markup.whitespace.pre-newline'] : [])] : cleanReqs(parent)),
				'markup.expression-tag.update'
			],
			desc: pw
				? `The compile option preserveWhitespace: true keeps the white space of a ${parent} element and of the edges of the fragment as written`
				: `With the compile option preserveWhitespace: false, the white space of a ${parent} element and of the edges of the fragment is processed by CleanFragmentNodes`,
			cValues: [true]
		};
	},
	ns(r) {
		const ns = pick(r, ['svg', 'svg', 'mathml', 'html', 'el-wins']);
		const leafTag = ns === 'mathml' ? 'mn' : 'rect';
		const dynTag = ns === 'mathml' ? "'mi'" : pick(r, ["'rect'", "'a'", "'circle'"]);
		const reg = ns === 'mathml' ? { t: 'el', name: 'mi', kids: [{ t: 'expr', e: 'x' }] } : { t: 'el', name: leafTag, attrs: [{ name: 'width', v: "'' + x", e: true }] };
		const dyn = { t: 'dyn', tag: dynTag, attrs: [{ name: 'data-x', v: "'' + x", e: true }] };
		const shape = pick(r, ['flat', 'block']);
		let root;
		if (ns === 'html' || ns === 'el-wins') root = shape === 'flat' ? [dyn] : [{ t: 'if', test: 'c', kids: [dyn] }];
		else root = shape === 'flat' ? [reg, dyn] : [{ t: 'if', test: 'c', kids: [dyn], alt: [reg] }];
		const where = pick(r, ['own', 'div']);
		const holder = where === 'div' || ns === 'html' || ns === 'el-wins' ? 'div' : ns === 'mathml' ? 'math' : 'svg';
		const co = { namespace: ns === 'el-wins' ? 'svg' : ns };
		const child = ns === 'el-wins' ? [{ t: 'options', attrs: [{ name: 'namespace', v: 'html' }] }, ...root] : root;
		return {
			co,
			nodes: [{ t: 'el', name: holder, kids: [CHILD] }],
			child,
			req: [
				...(ns === 'el-wins' ? ['options.combine.element-wins', 'options.namespace'] : ['options.namespace', 'ns.option', 'svelte-element.ns.option']),
				...(ns === 'svg' || ns === 'mathml' ? ['ns.root-inferred'] : []),
				...(ns === 'mathml' ? ['svelte-element.ns.mathml'] : []),
				'attr.runtime.update',
				'svelte-element.tag-same',
				...(shape === 'block' ? ['if.update.same-branch'] : [])
			],
			desc:
				ns === 'el-wins'
					? '<svelte:options namespace="html"> takes precedence over the compile option namespace: "svg" for the svelte:element at the root of the component'
					: `The compile option namespace: "${ns}" is the namespace of the ${shape === 'block' ? 'if block at the ' : ''}root of a component (regular elements and svelte:element) placed in a ${holder} element`,
			cValues: [true, false, 1, 0]
		};
	}
};

// ---------------------------------------------------------------------------------------------
// Tests

const CANON = `function canon(nodes) {
	let out = '';
	let text = '';
	const esc = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
	const escA = (s) => s.replace(/&/g, '&amp;').replace(/"/g, '&quot;');
	const ns = (el) => (el.namespaceURI === 'http://www.w3.org/2000/svg' ? 'svg:' : el.namespaceURI === 'http://www.w3.org/1998/Math/MathML' ? 'math:' : '');
	for (const n of nodes) {
		if (n.nodeType === 3) text += n.data;
		else if (n.nodeType === 1) {
			out += esc(text);
			text = '';
			const attrs = [...n.attributes].map((a) => [a.name, a.value]);
			attrs.sort((x, y) => (x[0] < y[0] ? -1 : x[0] > y[0] ? 1 : 0));
			const tag = ns(n) + n.localName;
			out += '<' + tag + attrs.map(([k, v]) => ' ' + k + '="' + escA(v) + '"').join('') + '>' + canon(n.childNodes) + '</' + tag + '>';
		}
	}
	return out + esc(text);
}`;

/** The `<svelte:options>` of main.svelte: the namespace of its own elements is HTML whatever the
 *  compile option (options.combine.element-wins). */
const MAIN_OPTS = (prog) => (prog.co.namespace ? [{ t: 'options', attrs: [{ name: 'namespace', v: 'html' }] }] : []);

function mainSvelte(prog) {
	const lines = [];
	const opts = src(MAIN_OPTS(prog));
	if (opts) lines.push(opts);
	lines.push('<script>');
	if (prog.child) lines.push(`\timport Child from './Child.svelte';`);
	lines.push(`\tlet x = $state(${lit(prog.steps[0].x)});`);
	lines.push(`\tlet c = $state(${lit(prog.steps[0].c)});`);
	lines.push('\tconst steps = [');
	for (let i = 1; i < prog.steps.length; i++) {
		const as = ['x', 'c'].filter((k) => prog.steps[i][k] !== prog.steps[i - 1][k]).map((k) => `${k} = ${lit(prog.steps[i][k])};`);
		lines.push(`\t\t() => {${as.length ? ' ' + as.join(' ') + ' ' : ''}},`);
	}
	lines.push('\t];');
	lines.push('\tlet step = 0;');
	lines.push('</script>');
	// no white space between the output element and the button: with preserveWhitespace the
	// root fragment of main.svelte keeps it, outside the output element
	return lines.join('\n') + `\n<output>${src(prog.nodes)}</output><button onclick={() => steps[step++]()}>next</button>\n`;
}

function childSvelte(prog) {
	const opts = prog.child.filter((n) => n.t === 'options');
	const rest = prog.child.filter((n) => n.t !== 'options');
	// no white space between the options element, the script and the template, and none at the end:
	// the root fragment of the model is exactly the nodes of the program
	return `${src(opts)}<script>\n\tlet { x, c } = $props();\n</script>${src(rest)}`;
}

function testJs(prog, res) {
	const expected = res.steps.map((s) => s.html);
	const ids = res.steps.map((s) => s.elements);
	return `// Generated by tools/gen-lean-render-options-tests.js from the Lean model of client rendering
// with compile options (\`svelte-model render-options\`, formal/lean/SvelteRender/RowsOptions*.lean,
// Annex D.6). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The canonical DOM of the model (formal/lean/SvelteRender/Command.lean, \`canon\`): adjacent
 *  text nodes merged, attributes sorted, the tags of SVG and MathML elements prefixed. */
${CANON}

/** The DOM after mounting and after each step, as the model computes it. */
const expected = ${JSON.stringify(expected, null, '\t')};

/** The identity of each element, in document order, after each step (same identity: same node). */
const ids = ${JSON.stringify(ids)};

export default defineTest({
	spec: ${JSON.stringify([prog.req].flat())},
	description: ${JSON.stringify(`${prog.desc} (generated from the Lean model, seed ${prog.seed}; ${prog.modesReason})`)},
	kind: 'runtime',
	modes: ${JSON.stringify(prog.modes)},
	compileOptions: ${JSON.stringify(prog.co)},

	async test({ target, assert, flushSync, tick }) {
		const [output] = target.querySelectorAll('output');
		const [button] = target.querySelectorAll('button');
		flushSync();
		await tick();
		let els = [...output.querySelectorAll('*')];
		assert.equal(canon(output.childNodes), expected[0]);
		for (let i = 1; i < expected.length; i++) {
			button.click();
			flushSync();
			await tick();
			assert.equal(canon(output.childNodes), expected[i], 'step ' + i);
			const now = [...output.querySelectorAll('*')];
			assert.equal(now.length, ids[i].length, 'number of elements at step ' + i);
			for (let k = 0; k < now.length; k++) {
				const m = ids[i - 1].indexOf(ids[i][k]);
				if (m >= 0) assert.equal(now[k], els[m], 'element ' + k + ' kept at step ' + i);
				else assert.ok(!els.includes(now[k]), 'element ' + k + ' created at step ' + i);
			}
			els = now;
		}
	}
});
`;
}

function build() {
	const progs = [];
	for (const [fam, make] of Object.entries(families)) {
		for (let i = 0; i < PER_FAMILY; i++) {
			const seed = `${args.seed}/${fam}/${i}`;
			const r = rng(hash(seed));
			const prog = make(r);
			prog.seed = seed;
			prog.name = `${fam}-${String(i).padStart(3, '0')}`;
			prog.steps = steps(r, prog.cValues);
			const clientOnly =
				fam === 'ns'
					? 'the namespace that hydration gives to an element whose namespace the HTML parser decides otherwise is implementation-defined, so only the client mode runs'
					: null;
			prog.modes = clientOnly ? ['client'] : ['client', 'hydrate'];
			prog.modesReason = clientOnly ?? 'the server output is not modelled, so only the client and hydrate modes run';
			progs.push(prog);
		}
	}
	return progs;
}

function runModel(progs) {
	const input = progs.map((p) => ({
		main: 'Main',
		compileOptions: p.co,
		components: [
			{ name: 'Main', props: [], fragment: ast([...MAIN_OPTS(p), ...p.nodes]) },
			...(p.child ? [{ name: 'Child', props: [{ name: 'x', default: null }, { name: 'c', default: null }], fragment: ast(p.child) }] : [])
		],
		steps: p.steps.map((st) => [
			['x', lit(st.x)],
			['c', lit(st.c)]
		])
	}));
	const out = execFileSync(args.model, ['render-options'], { cwd: LEAN, input: JSON.stringify(input), maxBuffer: 1 << 28 }).toString();
	return JSON.parse(out);
}

function main() {
	const progs = build();
	const results = runModel(progs);
	const outDir = args.check ? fs.mkdtempSync(path.join(os.tmpdir(), 'lean-options-')) : args.out;
	if (!args.check) fs.rmSync(outDir, { recursive: true, force: true });
	fs.mkdirSync(outDir, { recursive: true });
	let written = 0;
	const skipped = [];
	for (let i = 0; i < progs.length; i++) {
		const prog = progs[i];
		const res = results[i];
		if (res.error || res.steps.some((s) => s.error)) {
			skipped.push(`${prog.name}: ${JSON.stringify(res.error ?? res.steps.find((s) => s.error).error)}`);
			continue;
		}
		// update_view: the operational result is the denotational one
		for (const s of res.steps) if (s.html !== s.rendered) throw new Error(`${prog.name}: update and render disagree`);
		const dir = path.join(outDir, prog.name);
		fs.mkdirSync(dir, { recursive: true });
		fs.writeFileSync(path.join(dir, 'main.svelte'), mainSvelte(prog));
		if (prog.child) fs.writeFileSync(path.join(dir, 'Child.svelte'), childSvelte(prog));
		fs.writeFileSync(path.join(dir, 'test.js'), testJs(prog, res));
		written++;
	}
	console.log(`${written} tests written to ${path.relative(ROOT, outDir)}${skipped.length ? `, ${skipped.length} programs skipped:` : ''}`);
	for (const s of skipped) console.log('  ' + s);
	if (args.check) {
		let d = '';
		try {
			execFileSync('diff', ['-r', outDir, args.out], { stdio: 'pipe' });
		} catch (e) {
			d = e.stdout.toString();
		}
		fs.rmSync(outDir, { recursive: true, force: true });
		if (d) {
			console.log(d.slice(0, 4000));
			process.exit(1);
		}
		console.log('up to date');
	}
}

main();
