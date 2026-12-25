#!/usr/bin/env node
// Generates the conformance tests of tests/suite/90-formal-pkg-22-custom-renderers-01 from the Lean
// model of formal/lean/SvelteElements/Pkg22CustomRenderers01*.lean: the selection of the renderer of
// a component, its renderer module, svelte/renderer and the server output (Annex D.12).
//
//   node tools/lean-packages/22-custom-renderers-01.js [--check] [--model "<command>"]
//
// - `project-*`: components in several directories with renderer modules; the model compiles and
//   mounts them (`Project.compileClient`, `Project.mountComp`) and gives the tree with the renderer
//   that made each element.
// - `result-*`, `true-*`, `string-*`: compilations of one component; the model gives the error codes.
// - `create-*`: calls of `createRenderer` (`callRendererExport`).
// - `server-*`: server renders (`Srv.renderPage`); the model gives the body, the head, the logs and the
//   style sheets.
//
// `--model` is a shell command that reads the JSON input on stdin (default:
// formal/lean/.lake/build/bin/svelte-model elements-pkg-22-custom-renderers-01).

import { execSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const KEY = '22-custom-renderers-01';
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const outDir = path.join(root, 'tests/suite/90-formal-pkg-' + KEY);
const args = process.argv.slice(2);
const check = args.includes('--check');
const modelArg = args.indexOf('--model');
const model =
	modelArg >= 0
		? args[modelArg + 1]
		: path.join(root, 'formal/lean/.lake/build/bin/svelte-model') + ' elements-pkg-' + KEY;
const RANDOM_PROJECTS = 24;
const RANDOM_SERVER = 20;

/** mulberry32 */
function rngOf(s) {
	let a = s >>> 0;
	const next = () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	return {
		int: (lo, hi) => lo + Math.floor(next() * (hi - lo + 1)),
		pick: (xs) => xs[Math.floor(next() * xs.length)],
		chance: (p) => next() < p
	};
}

/** @param {any[]} inputs */
function run(inputs) {
	const out = JSON.parse(
		execSync(model, { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 })
	);
	inputs.forEach((_, i) => {
		if (out[i]?.error !== undefined) throw new Error(`model: ${JSON.stringify(out[i])}`);
	});
	return out;
}

const js = (v) => JSON.stringify(v, null, '\t').replace(/\n/g, '\n\t');
const dirOf = (p) => p.split('/').slice(0, -1);
/** The relative specifier from the module `from` to the module `to`. */
function relative(from, to) {
	const r = path.posix.relative(dirOf(from).join('/'), to);
	return r.startsWith('.') ? r : './' + r;
}

/* ------------------------------------------------------------------ sources */

/** The value of the `customRenderer` attribute; the forms of `Cmd.optionAttr`. */
const T = (text) => ({ text });
const E = (expr) => ({ expr });
const NULL = { null: true };

function attrSource(a) {
	if (!a) return '';
	const v =
		a.text !== undefined ? `"${a.text}"` : a.expr !== undefined ? `{${JSON.stringify(a.expr)}}` : '{null}';
	return `<svelte:options customRenderer=${v} />\n`;
}

function importSource(i) {
	return i.default
		? `import ${i.default} from ${JSON.stringify(i.source)};`
		: `import { ${i.named} as ${i.as} } from ${JSON.stringify(i.source)};`;
}

function nodeSource(n) {
	if (n.text !== undefined) return n.text;
	if (n.html !== undefined) return `{@html ${JSON.stringify(n.html)}}`;
	if (n.use !== undefined) return `<${n.use} />`;
	const dirs = (n.dirs ?? []).map(([k, x]) => ` ${k}:${x}`).join('');
	if (n.selfClosing) return `<${n.el}${dirs} />`;
	return `<${n.el}${dirs}>${(n.children ?? []).map(nodeSource).join('')}</${n.el}>`;
}

function componentSource(f) {
	const script = (f.imports ?? []).length
		? `<script>\n${f.imports.map((i) => '\t' + importSource(i) + '\n').join('')}</script>\n`
		: '';
	return attrSource(f.attr) + script + f.nodes.map(nodeSource).join('') + '\n';
}

const LIB = `// The renderers of the generated tests: object trees whose elements record the renderer that made them.

export function makeRenderer(id, { embed = true, host = true } = {}) {
	const r = {
		id,
		createFragment: () => ({ type: 'fragment', children: [], parent: null }),
		createElement: (name) => ({ type: 'element', maker: id, name, attributes: {}, children: [], parent: null }),
		createText: (data) => ({ type: 'text', data, parent: null }),
		createComment: (data) => ({ type: 'comment', data, parent: null }),
		getNodeType: (node) => node.type,
		getText: (node) => node.data,
		setText(node, text) {
			node.data = text;
		},
		getAttribute: (element, name) => element.attributes[name] ?? null,
		setAttribute(element, name, value) {
			element.attributes[name] = value;
		},
		removeAttribute(element, name) {
			delete element.attributes[name];
		},
		hasAttribute: (element, name) => name in element.attributes,
		getFirstChild: (node) => node.children[0] ?? null,
		getLastChild: (node) => node.children.at(-1) ?? null,
		getNextSibling(node) {
			const siblings = node.parent?.children ?? [];
			return siblings[siblings.indexOf(node) + 1] ?? null;
		},
		getParent: (node) => node.parent,
		insert(parent, node, anchor) {
			const nodes = node.type === 'fragment' ? node.children.slice() : [node];
			for (const child of nodes) r.remove(child);
			const index = anchor ? parent.children.indexOf(anchor) : parent.children.length;
			if (index === -1) throw new Error('anchor is not a child of parent');
			parent.children.splice(index, 0, ...nodes);
			for (const child of nodes) child.parent = parent;
		},
		remove(node) {
			if (!node.parent) return;
			node.parent.children.splice(node.parent.children.indexOf(node), 1);
			node.parent = null;
		},
		addEventListener() {},
		removeEventListener() {}
	};
	if (embed) {
		r.embed = ({ host }) => {
			const container = r.createFragment();
			const node = host === null ? document.createElement('crossing-point') : host.createElement('crossing');
			node.crossing = { label: 'embed ' + id, container };
			return { node, container, destroy() {} };
		};
	}
	if (host) {
		r.host = ({ guest }) => {
			const node = r.createElement('crossing');
			const container = guest === null ? document.createElement('div') : guest.createFragment();
			node.crossing = { label: 'host ' + (guest === null ? 'dom' : guest.id), container };
			return { node, container, destroy() {} };
		};
	}
	return r;
}

/**
 * The children of a DOM node or an object node: \`<name>\` is an element of the DOM, \`<1:name>\` an
 * element made by the renderer 1, \`{embed 1|...}\` and \`{host dom|...}\` the content of a crossing.
 */
export function show(node) {
	return [...(node.childNodes ?? node.children)].map(showNode).join('');
}

function showNode(node) {
	if (node.crossing) return \`{\${node.crossing.label}|\${show(node.crossing.container)}}\`;
	if (node.nodeType !== undefined) {
		if (node.nodeType === 3) return node.data;
		if (node.nodeType !== 1) return '';
		const name = node.localName;
		return \`<\${name}>\${show(node)}</\${name}>\`;
	}
	if (node.type === 'text') return node.data;
	if (node.type !== 'element') return '';
	return \`<\${node.maker}:\${node.name}>\${show(node)}</\${node.maker}:\${node.name}>\`;
}
`;

/** A renderer module: `exports` as in `Cmd.project`. */
function rendererSource(f) {
	const created = f.exports.some((e) => e.created);
	let s = created ? `import { createRenderer } from 'svelte/renderer';\n` : '';
	s += `import { makeRenderer } from '${relative(f.path, 'lib.js')}';\n\n`;
	for (const e of f.exports) {
		const { id, embed = true, host = true } = e.renderer ?? {};
		const opts = embed && host ? '' : `, { embed: ${embed}, host: ${host} }`;
		const make = e.renderer ? `makeRenderer(${id}${opts})` : `'not a renderer'`;
		const v = e.created ? `createRenderer(${make})` : make;
		s += e.name === 'default' ? `export default ${v};\n` : `export const ${e.name} = ${v};\n`;
	}
	return s;
}

/* ------------------------------------------------------------------ options */

const jsValue = (v) =>
	({
		undefined: 'undefined',
		null: 'null',
		true: 'true',
		false: 'false',
		array: '[]',
		object: '{}',
		function: '() => null'
	})[v.kind] ?? (v.kind === 'number' ? v.value : JSON.stringify(v.value));

const S = (value) => ({ kind: 'string', value });
const K = (kind) => ({ kind });
const num = { kind: 'number', value: '1' };

/** The option as JavaScript source; `null` when it is absent. A function finds the longest path of its
 *  table that ends the filename. */
function optionSource(o) {
	if (o.kind === 'undefined') return null;
	if (!o.fn) return jsValue(o);
	const rows = [...o.fn].sort((a, b) => b.filename.length - a.filename.length);
	const table = rows.map((r) => `\t['/${r.filename}', ${jsValue(r.result)}]`).join(',\n');
	return {
		file: `const results = [\n${table}\n];\n\n/** The renderer module of a component, by its filename */\nexport function customRenderer({ filename }) {\n\tconst row = results.find(([end]) => ('/' + filename.replaceAll('\\\\', '/')).endsWith(end));\n\treturn row ? row[1] : ${jsValue(o.other)};\n}\n`,
		value: 'customRenderer'
	};
}

/** The file of a function option. It is not part of test.js, since the harness caches compiled
 *  components by the files of the test without test.js and by the compile options as JSON, which has
 *  no functions: a changed function would not be noticed. */
const optionFiles = (o) => {
	const source = optionSource(o);
	return source?.file ? { 'option.js': source.file } : {};
};

function testFile({ spec, description, kind, option, extra = [], fields, imports = [], pre = '' }) {
	const o = option && optionSource(option);
	const v = o && typeof o === 'object' ? o.value : o;
	if (o?.file) imports = [...imports, `import { customRenderer } from './option.js';`];
	const opts = [];
	if (extra.length) opts.push(...extra);
	if (v) opts.push(v === 'customRenderer' ? 'experimental: { customRenderer }' : `experimental: { customRenderer: ${v} }`);
	return `import { defineTest } from '#harness';
${imports.join('\n')}${imports.length ? '\n' : ''}${pre ? '\n' + pre : ''}
// Generated by tools/lean-packages/${KEY}.js
export default defineTest({
	spec: ${JSON.stringify(spec).replaceAll('"', "'").replaceAll(',', ', ')},
	description: ${JSON.stringify(description)},
	kind: '${kind}',
${opts.length ? `\tcompileOptions: { ${opts.join(', ')} },\n` : ''}${fields.map((f) => '\t' + f).join(',\n')}
});
`;
}

/* ------------------------------------------------------------------ projects */

const el = (name, ...children) => ({ el: name, children });
const t = (text) => ({ text });
const use = (name) => ({ use: name });
const def = (name, source) => ({ source, default: name });
const rmod = (p, id, more = {}) => ({ path: p, exports: [{ name: 'default', renderer: { id: String(id) }, ...more }] });

/** The components of the packages `kit` and `kit2`, and how bare specifiers resolve in them. */
const PACKAGE = (dir, target) => ({
	dir,
	json: {
		name: dir + '-package',
		type: 'module',
		imports: { '#gl': './' + target },
		exports: { './gl': './' + target }
	},
	bare: [
		{ scope: dir, specifier: '#gl', target: `${dir}/${target}` },
		{ scope: dir, specifier: dir + '-package/gl', target: `${dir}/${target}` }
	]
});

const SELECT = ['renderer.select.resolution', 'renderer.select.default-export'];

/** @type {Array<{ name: string, spec: string[], description: string, option: any, packages?: any[], files: any[] }>} */
const PROJECTS = [
	{
		name: 'relative-directories',
		spec: ['renderer.select.attribute', ...SELECT],
		description:
			'The same relative specifier selects the renderer module next to each component, and ../ goes up from the directory of the component',
		option: K('true'),
		files: [
			{
				path: 'main.svelte',
				imports: [def('A', './a/View.svelte'), def('B', './a/b/View.svelte'), def('C', './View.svelte')],
				nodes: [el('p', t('x')), use('A'), use('B'), use('C')]
			},
			{ path: 'View.svelte', attr: T('./gl.js'), nodes: [el('box', t('root'))] },
			{ path: 'a/View.svelte', attr: T('./gl.js'), nodes: [el('box', t('a'))] },
			{ path: 'a/b/View.svelte', attr: E('../../gl.js'), nodes: [el('box', t('b'))] },
			rmod('gl.js', 1),
			rmod('a/gl.js', 2),
			rmod('a/b/gl.js', 3)
		]
	},
	{
		name: 'default-export',
		spec: ['renderer.select.attribute', ...SELECT, 'renderer.module.create-renderer'],
		description: 'The renderer is the default export of the module, whatever its other exports are and wherever they stand',
		option: K('true'),
		files: [
			{ path: 'main.svelte', imports: [def('A', './A.svelte'), def('B', './B.svelte')], nodes: [use('A'), use('B')] },
			{ path: 'A.svelte', attr: T('./one.js'), nodes: [el('box', t('a'))] },
			{ path: 'B.svelte', attr: T('./two.js'), nodes: [el('box', t('b'))] },
			{
				path: 'one.js',
				exports: [
					{ name: 'renderer', renderer: { id: '1' } },
					{ name: 'default', renderer: { id: '2' } },
					{ name: 'customRenderer', renderer: { id: '3' } }
				]
			},
			{
				path: 'two.js',
				exports: [
					{ name: 'default', renderer: { id: '4' }, created: true },
					{ name: 'renderer', renderer: { id: '5' }, created: true }
				]
			}
		]
	},
	{
		name: 'bare-attribute',
		spec: ['renderer.select.attribute', ...SELECT],
		description:
			'A bare specifier (a subpath import, a package name) is resolved as in an import declaration of the component: the same specifier is another module in another package',
		option: K('true'),
		packages: [PACKAGE('kit', 'gl.js'), PACKAGE('kit2', 'src/gl.js')],
		files: [
			{
				path: 'main.svelte',
				imports: [def('A', './kit/A.svelte'), def('B', './kit/B.svelte'), def('C', './kit2/A.svelte')],
				nodes: [use('A'), use('B'), use('C')]
			},
			{ path: 'kit/A.svelte', attr: T('#gl'), nodes: [el('box', t('a'))] },
			{ path: 'kit/B.svelte', attr: T('kit-package/gl'), nodes: [el('box', t('b'))] },
			{ path: 'kit2/A.svelte', attr: E('#gl'), nodes: [el('box', t('c'))] },
			rmod('kit/gl.js', 1),
			rmod('kit2/src/gl.js', 2)
		]
	},
	{
		name: 'string-option',
		spec: ['renderer.select.string', 'renderer.select.attribute', 'renderer.select.attribute-null', ...SELECT],
		description:
			'A String option is the renderer module of each component without the attribute, resolved from that component; a String or null attribute wins',
		option: S('#gl'),
		packages: [PACKAGE('kit', 'gl.js'), PACKAGE('kit2', 'src/gl.js')],
		files: [
			{
				path: 'main.svelte',
				attr: NULL,
				imports: [def('A', './kit/A.svelte'), def('B', './kit/B.svelte'), def('C', './kit/C.svelte'), def('D', './kit2/A.svelte')],
				nodes: [el('p', use('A')), use('B'), use('C'), use('D')]
			},
			{ path: 'kit/A.svelte', nodes: [el('box', t('a'))] },
			{ path: 'kit/B.svelte', attr: T('../own.js'), nodes: [el('box', t('b'))] },
			{ path: 'kit/C.svelte', attr: NULL, nodes: [el('p', t('c'))] },
			{ path: 'kit2/A.svelte', nodes: [el('box', t('d'))] },
			rmod('kit/gl.js', 1),
			rmod('kit2/src/gl.js', 2),
			rmod('own.js', 3)
		]
	},
	{
		name: 'function-option',
		spec: ['renderer.select.function', 'renderer.select.attribute', 'renderer.select.attribute-null', ...SELECT],
		description:
			'A function option selects the renderer module by the filename of each component without the attribute, null being the DOM; the attribute wins, also over an invalid result',
		option: {
			fn: [
				{ filename: 'main.svelte', result: K('null') },
				{ filename: 'a/View.svelte', result: S('./gl.js') },
				{ filename: 'b/View.svelte', result: S('../a/other.js') },
				{ filename: 'Null.svelte', result: S('./missing.js') },
				{ filename: 'Own.svelte', result: num }
			],
			other: K('undefined')
		},
		files: [
			{
				path: 'main.svelte',
				imports: [def('A', './a/View.svelte'), def('B', './b/View.svelte'), def('C', './Null.svelte'), def('D', './Own.svelte')],
				nodes: [use('A'), use('B'), use('C'), use('D')]
			},
			{ path: 'a/View.svelte', nodes: [el('box', t('a'))] },
			{ path: 'b/View.svelte', nodes: [el('box', t('b'))] },
			{ path: 'Null.svelte', attr: NULL, nodes: [el('p', t('c'))] },
			{ path: 'Own.svelte', attr: T('./a/other.js'), nodes: [el('box', t('d'))] },
			rmod('a/gl.js', 1),
			rmod('a/other.js', 2)
		]
	},
	...['undefined', 'true'].map((kind) => ({
		name: kind === 'true' ? 'true-dom' : 'absent-dom',
		spec: ['renderer.select.true'],
		description:
			kind === 'true'
				? 'With the option true, components without the attribute render to the DOM as without the option (the test absent-dom has the same components and tree)'
				: 'The components of the test true-dom without the option',
		option: K(kind),
		files: [
			{ path: 'main.svelte', imports: [def('A', './A.svelte')], nodes: [el('p', t('x'), { html: '<b>h</b>' }), use('A'), { html: '<i>i</i>j' }] },
			{ path: 'A.svelte', nodes: [el('section', el('div', t('a')), { html: '<b>k</b>' }), t('z')] }
		]
	}))
];

function randomProject(rng, i) {
	const kind = ['true', 'string', 'fn'][i % 3];
	const dirs = ['', 'a/', 'a/b/', 'kit/', 'kit2/sub/'];
	const packages = [PACKAGE('kit', 'gl.js'), PACKAGE('kit2', 'gl.js')];
	const mods = ['kit/gl.js', 'kit2/gl.js'];
	for (const d of dirs) if (d !== 'kit/' && rng.chance(0.7)) mods.push(d + 'gl.js');
	if (rng.chance(0.5)) mods.push('a/other.js');
	const files = mods.map((p, k) => {
		const id = k + 1;
		const exports = [{ name: 'default', renderer: { id: String(id) }, created: rng.chance(0.4) }];
		if (rng.chance(0.4)) exports.push({ name: 'renderer', renderer: { id: String(id + 10) }, created: rng.chance(0.4) });
		if (rng.chance(0.3)) exports.unshift({ name: 'gl' });
		return { path: p, exports };
	});
	/** A specifier for a renderer module in the component `p`. */
	const specifier = (p) => {
		const pkg = packages.find((q) => p.startsWith(q.dir + '/'));
		if (pkg && rng.chance(0.5)) return rng.pick(pkg.bare).specifier;
		return relative(p, rng.pick(mods));
	};
	const n = rng.int(3, 6);
	const comps = ['main.svelte', ...Array.from({ length: n }, (_, k) => `${rng.pick(dirs)}C${k + 1}.svelte`)];
	const fn = [];
	const out = comps.map((p, k) => {
		const inPackage = packages.some((q) => p.startsWith(q.dir + '/'));
		let attr;
		const r = k === 0 ? 0.99 : Math.min(rng.int(0, 99) / 100, 0.99);
		if (r < 0.35) attr = (rng.chance(0.5) ? T : E)(specifier(p));
		else if (r < 0.5) attr = NULL;
		else if (kind === 'string' && !inPackage) attr = k > 0 && rng.chance(0.5) ? T(specifier(p)) : NULL;
		let custom = attr ? attr !== NULL : kind === 'string';
		if (kind === 'fn') {
			if (attr) fn.push({ filename: p, result: rng.pick([num, K('undefined'), K('null'), S('./missing.js')]) });
			else {
				custom = k > 0 && rng.chance(0.7);
				fn.push({ filename: p, result: custom ? S(specifier(p)) : K('null') });
			}
		}
		// each component uses later ones; every component is used at least by the one before it
		const uses = [];
		if (k + 1 < comps.length) uses.push(k + 1);
		for (let j = k + 2; j < comps.length; j++) if (rng.chance(0.25)) uses.push(j);
		const names = custom ? ['box', 'mesh', 'group'] : ['div', 'section'];
		let texts = 0;
		const text = () => t(`t${k}${'abcdefgh'[texts++]}`);
		const nodes = [];
		for (const j of uses) {
			const u = use('C' + j);
			nodes.push(rng.pick([() => u, () => el(rng.pick(names), u), () => el(rng.pick(names), text(), u)])());
		}
		nodes.push(el(rng.pick(names), text()));
		if (!custom && rng.chance(0.4)) nodes.push({ html: `<b>h${k}</b>` });
		if (rng.chance(0.4)) nodes.push(text());
		return { path: p, attr, imports: uses.map((j) => def('C' + j, relative(p, comps[j]))), nodes };
	});
	const spec = {
		true: ['renderer.select.true', 'renderer.select.attribute', 'renderer.select.attribute-null'],
		string: ['renderer.select.string', 'renderer.select.attribute', 'renderer.select.attribute-null'],
		fn: ['renderer.select.function', 'renderer.select.attribute', 'renderer.select.attribute-null']
	}[kind];
	return {
		name: `random-${String(i + 1).padStart(2, '0')}`,
		spec: [...spec, ...SELECT],
		description: `Random components with the option ${{ true: 'true', string: 'a String', fn: 'a function' }[kind]}: the renderer of each one`,
		option: kind === 'true' ? K('true') : kind === 'string' ? S('#gl') : { fn, other: K('undefined') },
		packages,
		files: [...out, ...files]
	};
}

const projectInput = (p) => ({
	mode: 'project',
	main: 'main.svelte',
	option: p.option,
	bare: (p.packages ?? []).flatMap((q) => q.bare),
	files: p.files
});

function projectFiles(p, res) {
	const errors = res.components.filter((c) => c.errors.length);
	if (errors.length || res.mount.html === undefined) throw new Error(`${p.name}: ${JSON.stringify(res)}`);
	const files = { 'lib.js': LIB, ...optionFiles(p.option) };
	for (const q of p.packages ?? []) files[`${q.dir}/package.json`] = JSON.stringify(q.json, null, '\t') + '\n';
	for (const f of p.files) files[f.path] = f.exports ? rendererSource(f) : componentSource(f);
	files['test.js'] = testFile({
		spec: p.spec,
		description: p.description,
		kind: 'runtime',
		option: p.option,
		imports: [`import { show } from './lib.js';`],
		fields: [`test({ assert, target }) {\n\t\tassert.equal(show(target), ${JSON.stringify(res.mount.html)});\n\t}`]
	});
	return files;
}

/* ------------------------------------------------------------------ compilations */

const plain = [el('p', t('x'))];
const COMPILE = [
	...[K('undefined'), K('true'), K('false'), num, K('array'), K('object'), K('function')].map((v) => ({
		name: 'result-' + v.kind,
		spec: ['renderer.select.function-invalid'],
		description: `A function option that returns a value that is neither a String nor null (${v.kind})`,
		option: { fn: [], other: v },
		file: { nodes: plain }
	})),
	...[K('null'), S('./gl.js'), S('../gl.js'), S('pkg/gl')].map((v, i) => ({
		name: 'result-valid-' + (i + 1),
		spec: ['renderer.select.function', 'renderer.select.function-invalid'],
		description: `A function option may return ${v.kind === 'null' ? 'null' : JSON.stringify(v.value)}`,
		option: { fn: [], other: v },
		file: { nodes: plain }
	})),
	{
		name: 'result-by-filename-invalid',
		spec: ['renderer.select.function', 'renderer.select.function-invalid'],
		description: 'The result for the filename of the component is invalid, the other ones are not',
		option: { fn: [{ filename: 'main.svelte', result: K('undefined') }], other: K('null') },
		file: { nodes: plain }
	},
	{
		name: 'result-by-filename-valid',
		spec: ['renderer.select.function', 'renderer.select.function-invalid'],
		description: 'The result for the filename of the component is valid, the other ones are not',
		option: { fn: [{ filename: 'main.svelte', result: K('null') }], other: K('undefined') },
		file: { nodes: plain }
	},
	...[NULL, T('./gl.js')].map((attr, i) => ({
		name: 'result-overridden-' + (i ? 'string' : 'null'),
		spec: [i ? 'renderer.select.attribute' : 'renderer.select.attribute-null', 'renderer.select.function-invalid'],
		description: 'The attribute decides, so an invalid result of the function option is no error',
		option: { fn: [], other: num },
		file: { attr, nodes: plain }
	})),
	// constructs that are errors in custom renderer components only
	...Object.entries({
		html: { nodes: [{ html: '<b>x</b>' }] },
		head: { nodes: [{ el: 'svelte:head', children: [] }] },
		window: { nodes: [{ el: 'svelte:window', selfClosing: true }] },
		on: { nodes: [{ el: 'button', dirs: [['on', 'click']], children: [t('x')] }] },
		transition: {
			imports: [{ source: 'svelte/transition', named: 'fade', as: 'fade' }],
			nodes: [{ el: 'p', dirs: [['transition', 'fade']], children: [t('x')] }]
		}
	}).flatMap(([name, file]) => [
		{
			name: 'true-' + name,
			spec: ['renderer.select.true'],
			description: 'With the option true, a construct that custom renderer components reject is accepted in a component without the attribute',
			option: K('true'),
			file
		},
		{
			name: 'string-' + name,
			spec: ['renderer.select.string'],
			description: 'With a String option, a component without the attribute is a custom renderer component: the construct is an error',
			option: S('pkg/gl'),
			file
		},
		{
			name: 'null-' + name,
			spec: ['renderer.select.attribute-null'],
			description: 'With a String option and a null attribute, the component is a DOM component: the construct is accepted',
			option: S('pkg/gl'),
			file: { ...file, attr: NULL }
		},
		{
			name: 'attribute-' + name,
			spec: ['renderer.select.attribute'],
			description: 'With the option true and a String attribute, the component is a custom renderer component: the construct is an error',
			option: K('true'),
			file: { ...file, attr: T('./gl.js') }
		}
	])
];

function compileFiles(c, res) {
	const { errors } = res.components[0];
	const codes = [...new Set(errors)];
	if (codes.length > 1) throw new Error(`${c.name}: ${codes}`);
	return {
		'main.svelte': componentSource(c.file),
		...optionFiles(c.option),
		'test.js': testFile({
			spec: c.spec,
			description: c.description,
			kind: codes.length ? 'compile-error' : 'compile',
			option: c.option,
			fields: codes.length ? [`error: { code: '${codes[0]}' }`] : []
		})
	};
}

/* ------------------------------------------------------------------ createRenderer */

const VALUES = {
	undefined: 'undefined',
	null: 'null',
	zero: '0',
	negativeZero: '-0',
	NaN: 'NaN',
	text: `'text'`,
	false: 'false',
	bigint: '1n',
	symbol: `Symbol('s')`,
	array: '[]',
	emptyObject: '{}',
	renderer: 'makeRenderer(1)',
	frozen: 'Object.freeze({ createFragment() {} })',
	nullPrototype: 'Object.create(null)',
	function: '() => {}',
	throwing: `new Proxy({}, { get() { throw new Error('read'); }, ownKeys() { throw new Error('read'); } })`
};
const names = Object.keys(VALUES);
const CALLS = [[], ...names.map((n) => [n]), ['renderer', 'text'], ['null', 'renderer'], ['undefined', 'renderer', 'zero']];
const callInput = (conditions, args) => ({ mode: 'call', conditions, name: 'createRenderer', args });
const SERVER_CALLS = [[], ['undefined'], ['renderer'], ['frozen']];

function createClientFiles(results) {
	const rows = CALLS.map((a, i) => {
		const r = results[i].returns;
		if (r === undefined) throw new Error(JSON.stringify(results[i]));
		return `[[${a.map((x) => `values.${x}`).join(', ')}], values.${r}]`;
	});
	return {
		'main.svelte.js': `export { createRenderer } from 'svelte/renderer';\n`,
		'lib.js': LIB,
		'test.js': testFile({
			spec: ['renderer.module.create-renderer'],
			description: 'createRenderer returns its first argument, whatever it is, without reading it (client only: on the server it throws, see create-server-*)',
			kind: 'runtime',
			imports: [`import { makeRenderer } from './lib.js';`],
			pre: `const values = {\n${names.map((n) => `\t${n}: ${VALUES[n]}`).join(',\n')}\n};\n\n// the arguments and the result\nconst calls = [\n${rows.map((r) => '\t' + r).join(',\n')}\n];\n`,
			fields: [
				`modes: ['client']`,
				`test({ module, assert }) {
		const keys = Object.keys(values.renderer);
		for (const [args, result] of calls) assert.ok(Object.is(module.createRenderer(...args), result));
		assert.deepEqual(Object.keys(values.renderer), keys);
	}`
			]
		})
	};
}

function createServerFiles(a, result) {
	if (result.throws === undefined) throw new Error(JSON.stringify(result));
	return {
		'main.svelte.js': `export { createRenderer } from 'svelte/renderer';\n`,
		'test.js': testFile({
			spec: ['renderer.server.module-stub'],
			description: 'createRenderer throws on the server, whatever its arguments are (server only: on the client it returns its argument, see create-client)',
			kind: 'runtime',
			fields: [
				`modes: ['server']`,
				`runtimeError: '${result.throws}'`,
				`testServer({ module }) {\n\t\tmodule.createRenderer(${a.map((x) => (x === 'renderer' ? '{ createFragment() {} }' : VALUES[x])).join(', ')});\n\t}`
			]
		})
	};
}

/* ------------------------------------------------------------------ server programs */

function snode(n) {
	const value = (v) => (typeof v === 'string' ? `{${v}}` : `"${v.text}"`);
	const attrs = (xs) => (xs ?? []).map(([k, v]) => ` ${k}=${value(v)}`).join('');
	const all = (xs) => (xs ?? []).map(snode).join('');
	if (n.text) return n.text.map((p) => (typeof p === 'string' ? p : `{${p.e}}`)).join('');
	if (n.html) return `{@html ${n.html}}`;
	if (n.el) return n.el === 'meta' ? `<meta${attrs(n.attrs)} />` : `<${n.el}${attrs(n.attrs)}>${all(n.children)}</${n.el}>`;
	if (n.if) return `{#if ${n.if}}${all(n.then)}${n.else?.length ? '{:else}' + all(n.else) : ''}{/if}`;
	if (n.each) return `{#each ${n.each} as ${n.as}}${all(n.children)}${n.else?.length ? '{:else}' + all(n.else) : ''}{/each}`;
	if (n.key) return `{#key ${n.key}}${all(n.children)}{/key}`;
	if (n.boundary) return `<svelte:boundary>${all(n.boundary)}</svelte:boundary>`;
	if (n.render) return `{@render ${n.render}?.()}`;
	return n.children ? `<${n.use}${attrs(n.props)}>${all(n.children)}</${n.use}>` : `<${n.use}${attrs(n.props)} />`;
}

function usesOf(nodes, out = new Set()) {
	for (const n of nodes ?? []) {
		if (n.use) out.add(n.use);
		for (const k of ['children', 'then', 'else', 'boundary']) if (Array.isArray(n[k])) usesOf(n[k], out);
	}
	return out;
}

function serverSource(p, c) {
	const uses = [...usesOf(c.nodes)].sort();
	const lines = uses.map((u) => {
		const d = p.components.find((x) => x.name === u);
		return `import ${u} from ${JSON.stringify(relative(c.path, d.path))};`;
	});
	if (c.props?.length)
		lines.push(`let { ${c.props.map((x) => (x.default ? `${x.name} = ${x.default}` : x.name)).join(', ')} } = $props();`);
	for (const e of c.script ?? []) lines.push(`console.log(${e});`);
	return (
		attrSource(c.attr) +
		(lines.length ? `<script>\n${lines.map((l) => '\t' + l + '\n').join('')}</script>\n` : '') +
		c.nodes.map(snode).join('') +
		'\n' +
		(c.css ? `<style>\n\t:global(.x) { --mark: ${c.css}; }\n</style>\n` : '')
	);
}

const NOTHING = ['renderer.server.renders-nothing', 'renderer.server.no-script'];
const kids = [{ name: 'children' }];

/** @type {Array<{ name: string, description: string, option: any, components: any[] }>} */
const SERVER = [
	{
		name: 'around',
		description: 'A custom renderer component between, in and around DOM content: nothing of it is in the body, its script and those of its descendants do not run, and the DOM content around it is rendered',
		option: K('true'),
		components: [
			{
				name: 'Main',
				path: 'main.svelte',
				script: ['"main"'],
				nodes: [
					{ text: ['a'] },
					{ use: 'Scene', props: [['a', '1']], children: [{ el: 'p', attrs: [], children: [{ text: ['child'] }] }, { use: 'Dom' }] },
					{ text: ['b'] },
					{ el: 'div', attrs: [], children: [{ use: 'Scene' }] },
					{ use: 'Dom' }
				]
			},
			{
				name: 'Scene',
				path: 'Scene.svelte',
				attr: T('./gl.js'),
				props: [{ name: 'a', default: '0' }, { name: 'children' }],
				script: ['"scene" + a', 'null.x'],
				css: 'scene',
				nodes: [{ el: 'box', attrs: [], children: [{ render: 'children' }, { use: 'Dom' }] }, { text: [{ e: 'null.x' }] }]
			},
			{
				name: 'Dom',
				path: 'Dom.svelte',
				script: ['"dom"'],
				css: 'dom',
				nodes: [
					{ el: 'svelte:head', children: [{ el: 'meta', attrs: [['name', { text: 'dom' }]] }] },
					{ el: 'p', attrs: [], children: [{ text: ['dom'] }] }
				]
			}
		]
	},
	{
		name: 'root',
		description: 'The component passed to render is a custom renderer component by the option: the body and the head are empty',
		option: { fn: [{ filename: 'main.svelte', result: S('./gl.js') }], other: K('null') },
		components: [
			{ name: 'Main', path: 'main.svelte', script: ['"main"'], css: 'main', nodes: [{ el: 'box', attrs: [], children: [{ text: ['a'] }, { use: 'Dom' }] }] },
			{ name: 'Dom', path: 'Dom.svelte', script: ['"dom"'], nodes: [{ el: 'p', attrs: [], children: [{ text: ['dom'] }] }] }
		]
	},
	{
		name: 'string-option',
		description: 'With a String option, components without the attribute render nothing and those with a null attribute are rendered',
		option: S('pkg/gl'),
		components: [
			{ name: 'Main', path: 'main.svelte', attr: NULL, script: ['"main"'], nodes: [{ use: 'A' }, { el: 'p', attrs: [], children: [{ use: 'B' }] }] },
			{ name: 'A', path: 'A.svelte', script: ['"a"'], nodes: [{ el: 'box', attrs: [], children: [{ use: 'B' }] }] },
			{ name: 'B', path: 'B.svelte', attr: NULL, script: ['"b"'], nodes: [{ el: 'b', attrs: [], children: [{ text: ['b'] }] }] }
		]
	}
];

function randomServer(rng, i) {
	const kind = ['true', 'string', 'fn'][i % 3];
	const n = rng.int(3, 6);
	const fn = [];
	const components = Array.from({ length: n + 1 }, (_, k) => {
		const p = k === 0 ? 'main.svelte' : `C${k}.svelte`;
		const custom = k > 0 && rng.chance(0.45);
		let attr = custom ? T('./gl.js') : NULL;
		if (kind === 'true' && !custom && rng.chance(0.6)) attr = undefined;
		if (kind === 'string' && custom && rng.chance(0.7)) attr = undefined;
		if (kind === 'fn') {
			if (rng.chance(0.7)) attr = undefined;
			fn.push({ filename: p, result: attr ? num : custom ? S('./gl.js') : K('null') });
		}
		const names = custom ? ['box', 'mesh'] : ['div', 'section'];
		const later = [];
		for (let j = k + 1; j <= n; j++) later.push('C' + j);
		const scope = k === 0 ? ['1', '"m"'] : ['a', 'b'];
		let texts = 0;
		const text = (v) => ({ text: [`t${k}${'abcdefghijklmnopqrstuvwxyz'[texts++ % 26]}`, { e: rng.pick(v) }] });
		const nodes = (depth, v) => {
			const out = [];
			for (let c = rng.int(1, depth > 1 ? 3 : 2); c > 0; c--) {
				const kinds = ['text', 'el', 'use', 'use'];
				if (depth > 0) kinds.push('el', 'if', 'each', 'key', 'boundary');
				if (!custom) kinds.push('html');
				const q = rng.pick(kinds);
				if (q === 'use' && later.length) {
					const props = [['a', rng.pick([...v.slice(0, 1), '2', '3 + 4'])]];
					if (rng.chance(0.5)) props.push(['b', { text: 'p' + k }]);
					const u = { use: rng.pick(later), props };
					if (depth > 0 && rng.chance(0.4)) u.children = nodes(depth - 1, v);
					out.push(u);
				} else if (q === 'el')
					out.push({ el: rng.pick(names), attrs: rng.chance(0.4) ? [['title', rng.pick(v)]] : [], children: depth > 0 ? nodes(depth - 1, v) : [text(v)] });
				else if (q === 'if') out.push({ if: `${v[0]} < ${rng.int(1, 4)}`, then: nodes(depth - 1, v), else: rng.chance(0.5) ? nodes(depth - 1, v) : [] });
				else if (q === 'each') out.push({ each: rng.pick(['[1, 2]', '[]', '[3]']), as: 'x', children: nodes(depth - 1, [...v, 'x']), else: rng.chance(0.4) ? [text(v)] : [] });
				else if (q === 'key') out.push({ key: v[0], children: nodes(depth - 1, v) });
				else if (q === 'boundary') out.push({ boundary: nodes(depth - 1, v) });
				else if (q === 'html') out.push({ html: `"<i>h${k}</i>"` });
				else out.push({ el: rng.pick(names), attrs: [], children: [text(v)] });
			}
			return out;
		};
		const body = nodes(2, scope);
		if (k > 0 && rng.chance(0.7)) body.push({ render: 'children' });
		if (later.length) body.push({ use: later[0], props: [['a', '1']] });
		if (!custom && rng.chance(0.5)) body.unshift({ el: 'svelte:head', children: [{ el: 'meta', attrs: [['name', { text: 'm' + k }], ['content', scope[0]]] }] });
		return {
			name: k === 0 ? 'Main' : 'C' + k,
			path: p,
			attr,
			props: k === 0 ? [] : [{ name: 'a', default: '0' }, { name: 'b', default: '"d"' }, ...kids],
			script: [`"s${k} " + ${scope[0]}`],
			css: rng.chance(0.5) ? 'c' + k : undefined,
			nodes: body
		};
	});
	return {
		name: `random-${String(i + 1).padStart(2, '0')}`,
		description: `Random program with the option ${{ true: 'true', string: 'a String', fn: 'a function' }[kind]}: its body, head, logs and style sheets`,
		option: kind === 'true' ? K('true') : kind === 'string' ? S('pkg/gl') : { fn, other: K('undefined') },
		components
	};
}

const serverInput = (p) => ({
	mode: 'server',
	root: 'Main',
	option: p.option,
	files: p.components.map((c) => ({ path: c.path, attr: c.attr, nodes: [] })),
	components: p.components
});

function serverFiles(p, res) {
	if (res.result.body === undefined || !res.pruned || res.threw.length || !res.custom.length) throw new Error(`${p.name}: ${JSON.stringify(res)}`);
	const files = { ...Object.fromEntries(p.components.map((c) => [c.path, serverSource(p, c)])), ...optionFiles(p.option) };
	const body = `ssrHtml: ${JSON.stringify(res.result.body)}`;
	files['test.js'] = testFile({
		spec: NOTHING,
		description: p.description,
		kind: 'ssr',
		option: p.option,
		extra: [`css: 'injected'`],
		fields: [
			body.replace('ssrHtml', 'html'),
			`testServer({ head, logs, assert }) {
		const sheets = [...head.matchAll(/--mark:\\s*(\\w+)/g)].map((m) => m[1]);
		assert.deepEqual(sheets, ${JSON.stringify(res.sheets)});
		assert.htmlEqual(head.replace(/<style[^]*?<\\/style>/g, ''), ${JSON.stringify(res.result.head)});
		assert.deepEqual(logs, ${js(res.logs)});
	}`
		]
	});
	return files;
}

/* ------------------------------------------------------------------ output */

/** @type {Map<string, string>} */
const output = new Map();
const add = (name, files) => {
	for (const [f, s] of Object.entries(files)) output.set(`${name}/${f}`, s);
};

const projects = [...PROJECTS];
for (let i = 0; i < RANDOM_PROJECTS; i++) projects.push(randomProject(rngOf(2200 + i), i));
const programs = [...SERVER];
// programs in which no custom renderer component exists would not test anything
for (let i = 0, seed = 5100; i < RANDOM_SERVER; seed++) {
	const p = randomServer(rngOf(seed), i);
	const [r] = run([serverInput(p)]);
	if (r.custom.length === 0) continue;
	programs.push(p);
	i++;
}
const compileInput = (c) => ({ mode: 'project', main: 'main.svelte', option: c.option, files: [{ path: 'main.svelte', ...c.file }] });

const inputs = [
	...projects.map(projectInput),
	...COMPILE.map(compileInput),
	...CALLS.map((a) => callInput(['browser'], a)),
	...SERVER_CALLS.map((a) => callInput([], a)),
	...programs.map(serverInput)
];
const results = run(inputs);
let at = 0;
const take = (n) => results.slice(at, (at += n));
const [projectResults, compileResults, clientCalls, serverCalls, programResults] = [projects, COMPILE, CALLS, SERVER_CALLS, programs].map((x) => take(x.length));

projects.forEach((p, i) => add('project-' + p.name, projectFiles(p, projectResults[i])));
COMPILE.forEach((c, i) => add('compile-' + c.name, compileFiles(c, compileResults[i])));
add('create-client', createClientFiles(clientCalls));
SERVER_CALLS.forEach((a, i) => add(`create-server-${i + 1}`, createServerFiles(a, serverCalls[i])));
programs.forEach((p, i) => add('server-' + p.name, serverFiles(p, programResults[i])));

if (check) {
	const existing = fs.existsSync(outDir)
		? fs
				.readdirSync(outDir, { recursive: true })
				.map((f) => String(f).split(path.sep).join('/'))
				.filter((f) => fs.statSync(path.join(outDir, f)).isFile())
		: [];
	const problems = [];
	for (const [f, s] of output) {
		if (!existing.includes(f)) problems.push('missing: ' + f);
		else if (fs.readFileSync(path.join(outDir, f), 'utf8') !== s) problems.push('different: ' + f);
	}
	for (const f of existing) if (!output.has(f)) problems.push('extra: ' + f);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${path.relative(root, outDir)} is up to date (${output.size} files)`);
} else {
	fs.rmSync(outDir, { recursive: true, force: true });
	for (const [f, s] of output) {
		const file = path.join(outDir, f);
		fs.mkdirSync(path.dirname(file), { recursive: true });
		fs.writeFileSync(file, s);
	}
	console.log(`wrote ${new Set([...output.keys()].map((f) => f.split('/')[0])).size} tests to ${path.relative(root, outDir)}`);
}
