// Renderers for the spec markup extensions. Each returns a Tree (see tree.js).

import { h } from './tree.js';
import { href_for } from '../spec-index.js';

/**
 * @typedef {object} RenderContext
 * @property {import('../spec-index.js').SpecIndex} index
 * @property {string} base        site base path
 * @property {string} chapter     slug of the chapter the document belongs to ('' if outside spec/)
 * @property {(code: string, message: string) => void} warn
 */

/**
 * Inline code spans inside a title (`...`) become code nodes.
 * @param {string} title
 * @returns {import('./tree.js').Tree[]}
 */
export function title_nodes(title) {
	/** @type {import('./tree.js').Tree[]} */
	const out = [];
	let last = 0;
	for (const m of title.matchAll(/`([^`]+)`/g)) {
		if (m.index > last) out.push(title.slice(last, m.index));
		out.push({ code: m[1] });
		last = m.index + m[0].length;
	}
	if (last < title.length) out.push(title.slice(last));
	return out;
}

/**
 * The requirement badge.
 * @param {string} id
 */
export function req_marker(id) {
	return h('span', { class: 'req', id: `req-${id}` }, [h('a', { href: `#req-${id}`, title: `Requirement ${id}` }, [id])]);
}

/**
 * A cross reference.
 * @param {string} id
 * @param {RenderContext} ctx
 */
export function ref_link(id, ctx) {
	const entry = ctx.index.ids[id];
	if (!entry) {
		ctx.warn('unknown_ref', `unknown reference [[ref:${id}]]`);
		return h('span', { class: 'ref unknown', title: 'Unknown reference' }, [id]);
	}
	const href = href_for(ctx.base, entry.chapter, entry.kind === 'chapter' ? undefined : entry.anchor, ctx.chapter);
	if (entry.kind === 'req') {
		return h('a', { class: 'ref ref-req', href }, [{ code: id }]);
	}
	const number = entry.kind === 'chapter' && /^[A-Z]$/.test(entry.number) ? `Annex ${entry.number}` : entry.number;
	return h('a', { class: 'ref', href }, [h('span', { class: 'ref-num' }, [number]), ' ', ...title_nodes(entry.title)]);
}

/**
 * Inline markup used inside algorithm steps: `code`, [[ref:...]], [[req:...]] and links on
 * names of abstract operations defined somewhere in the spec.
 * @param {string} text
 * @param {RenderContext} ctx
 * @param {string} [self]   name of the operation being defined (not linked)
 * @returns {import('./tree.js').Tree[]}
 */
export function inline(text, ctx, self) {
	/** @type {import('./tree.js').Tree[]} */
	const out = [];
	let last = 0;
	const re = /`([^`]+)`|\[\[(req|ref):([^\]\s]+)\]\]|\b([A-Z][A-Za-z0-9]*)(?=\s*\()/g;
	for (const m of text.matchAll(re)) {
		if (m[4] !== undefined) {
			const op = ctx.index.operations[m[4]];
			if (!op || m[4] === self) continue;
			if (m.index > last) out.push(text.slice(last, m.index));
			const entry = ctx.index.ids[op];
			out.push(h('a', { class: 'op', href: href_for(ctx.base, entry.chapter, op, ctx.chapter) }, [m[4]]));
		} else {
			if (m.index > last) out.push(text.slice(last, m.index));
			if (m[1] !== undefined) out.push({ code: m[1] });
			else if (m[2] === 'req') out.push(req_marker(m[3]));
			else out.push(ref_link(m[3], ctx));
		}
		last = m.index + m[0].length;
	}
	if (last < text.length) out.push(text.slice(last));
	return out;
}

// ---------------------------------------------------------------------------------------------
// grammar blocks

const GRAMMAR_TOKEN =
	/(i?"(?:[^"\\]|\\.)*")|(\[(?:[^\]\\]|\\.)*\])|(@[A-Za-z][A-Za-z0-9]*)|([A-Za-z_][A-Za-z0-9_]*)|(::=|[\/()?*+&!.])|(\s+)|(.)/gy;

/**
 * @param {string} name
 * @param {RenderContext} ctx
 */
function nonterminal(name, ctx) {
	const def = ctx.index.nonterminals[name];
	const cls = name.startsWith('@') ? 'nt ext' : 'nt';
	if (!def) return h('var', { class: `${cls} undefined`, title: 'Not defined' }, [name]);
	return h('a', { class: cls, href: href_for(ctx.base, def.chapter, def.anchor, ctx.chapter) }, [h('var', {}, [name])]);
}

/**
 * @param {string} rhs
 * @param {RenderContext} ctx
 * @returns {import('./tree.js').Tree[]}
 */
function grammar_rhs(rhs, ctx) {
	/** @type {import('./tree.js').Tree[]} */
	const out = [];
	GRAMMAR_TOKEN.lastIndex = 0;
	let m;
	while ((m = GRAMMAR_TOKEN.exec(rhs))) {
		if (m[1]) {
			const ci = m[1].startsWith('i');
			const body = m[1].slice(ci ? 2 : 1, -1);
			out.push(
				h('code', { class: ci ? 't ci' : 't', title: ci ? 'ASCII case-insensitive' : undefined }, [
					h('span', { class: 'q' }, [ci ? 'i"' : '"']),
					body,
					h('span', { class: 'q' }, ['"'])
				])
			);
		} else if (m[2]) out.push(h('code', { class: 'cc' }, [m[2]]));
		else if (m[3]) out.push(nonterminal(m[3], ctx));
		else if (m[4]) out.push(nonterminal(m[4], ctx));
		else if (m[5]) out.push(h('span', { class: 'op' }, [m[5]]));
		else if (m[6]) out.push(' ');
		else out.push(m[7]);
	}
	return out;
}

/**
 * Renders a `grammar` fence.
 * @param {string} code
 * @param {RenderContext & { file: string, informative: boolean }} ctx
 */
export function render_grammar(code, ctx) {
	/** @type {{ name: string, lines: string[] }[]} */
	const productions = [];
	/** @type {import('./tree.js').Tree[]} */
	const children = [];

	for (const line of code.split('\n')) {
		if (line.trim() === '') continue;
		const m = /^([A-Za-z_][A-Za-z0-9_]*)[ \t]*::=[ \t]*(.*)$/.exec(line);
		if (m) {
			productions.push({ name: m[1], lines: m[2].trim() ? [m[2].trim()] : [] });
		} else if (/^\s/.test(line) && productions.length > 0) {
			productions[productions.length - 1].lines.push(line.trim());
		} else {
			ctx.warn('grammar_syntax', `grammar line is neither a definition nor a continuation: ${line}`);
			productions.push({ name: '', lines: [line.trim()] });
		}
	}

	for (const p of productions) {
		if (!p.name) {
			children.push(h('div', { class: 'production error' }, [h('code', {}, [p.lines[0]])]));
			continue;
		}
		const def = ctx.index.nonterminals[p.name];
		const defines_here = !ctx.informative && def && def.file === ctx.file;
		const id = defines_here ? `prod-${p.name}` : undefined;
		children.push(
			h('div', { class: 'production', id }, [
				h('span', { class: 'lhs' }, [
					defines_here
						? h('a', { class: 'nt', href: `#prod-${p.name}` }, [h('var', {}, [p.name])])
						: nonterminal(p.name, ctx)
				]),
				' ',
				h('span', { class: 'geq' }, ['::=']),
				' ',
				h(
					'span',
					{ class: 'rhs' },
					p.lines.map((l) => h('span', { class: 'rhs-line' }, grammar_rhs(l, ctx)))
				)
			])
		);
	}

	return h('div', { class: ctx.informative ? 'grammar informative' : 'grammar' }, children);
}

// ---------------------------------------------------------------------------------------------
// algorithm blocks

const STEP = /^(\s*)(?:\d+|[a-z]{1,2}|[ivxlc]+)\.[ \t]+(.*)$/;

/** @param {string} ws */
function width(ws) {
	return ws.replace(/\t/g, '    ').length;
}

/**
 * Renders an `algorithm` fence as an operation header followed by nested numbered steps.
 * @param {string} code
 * @param {RenderContext} ctx
 */
export function render_algorithm(code, ctx) {
	/** @typedef {{ text: string, children: Step[] }} Step */
	/** @type {string[]} */
	const header = [];
	/** @type {Step[]} */
	const root = [];
	/** @type {{ indent: number, list: Step[] }[]} */
	const stack = [{ indent: -1, list: root }];
	/** @type {Step | null} */
	let last = null;
	let last_indent = -1;

	for (const line of code.split('\n')) {
		if (line.trim() === '') continue;
		const m = STEP.exec(line);
		if (m) {
			const indent = width(m[1]);
			if (last && indent > last_indent) {
				stack.push({ indent, list: last.children });
			} else {
				while (stack.length > 1 && indent < stack[stack.length - 1].indent) stack.pop();
			}
			/** @type {Step} */
			const step = { text: m[2], children: [] };
			stack[stack.length - 1].list.push(step);
			last = step;
			last_indent = indent;
		} else if (last) {
			last.text += ' ' + line.trim();
		} else {
			header.push(line.trim());
		}
	}

	const head = header.join(' ');
	const self = /^([A-Z][A-Za-z0-9]*)\s*\(/.exec(head)?.[1];

	/**
	 * @param {Step[]} steps
	 * @returns {import('./tree.js').Tree}
	 */
	const list = (steps) =>
		h(
			'ol',
			{},
			steps.map((s) => h('li', {}, [...inline(s.text, ctx, self), ...(s.children.length ? [list(s.children)] : [])]))
		);

	/** @type {import('./tree.js').Tree[]} */
	const children = [];
	if (head) {
		/** @type {import('./tree.js').Tree[]} */
		let head_nodes;
		if (self) {
			const op = ctx.index.operations[self];
			head_nodes = [
				op
					? h('a', { class: 'op-name', href: href_for(ctx.base, ctx.index.ids[op].chapter, op, ctx.chapter) }, [self])
					: h('span', { class: 'op-name' }, [self]),
				...inline(head.slice(self.length), ctx, self)
			];
		} else {
			head_nodes = inline(head, ctx);
		}
		children.push(h('p', { class: 'algo-head' }, head_nodes));
	}
	if (root.length) children.push(list(root));
	return h('div', { class: 'algorithm' }, children);
}
