/**
 * The JavaScript of a component as `check-ignores` reads it (`JsFacts`,
 * formal/lean/SvelteStatic/Pkg02Markup05*.lean, sec-svelte-ignore): the comments, the spans of the
 * nodes and of the parenthesized expressions, and the literals, as an ECMAScript parser gives them.
 * Shared by tools/lean-packages/02-markup-05.js and tools/lean-check/unified-run.js.
 */
import { parse } from 'svelte/compiler';
import { cpMap } from './es.js';

const TEMPLATE_NODE = /^(Root|Fragment|Text|Comment|ExpressionTag|[A-Za-z]+Tag|IfBlock|EachBlock|AwaitBlock|KeyBlock|SnippetBlock|RegularElement|Component|SlotElement|TitleElement|Svelte[A-Za-z]+|Attribute|SpreadAttribute|[A-Za-z]+Directive|StyleSheet|Script)$/;

/** The expressions that parentheses can enclose. */
const EXPRESSION = /^(\w+Expression|Identifier|Literal|TemplateLiteral|MetaProperty)$/;

/**
 * The span of `n` with the white space, comments and parentheses around it.
 * @param {string} source @param {{ start: Map<number, any>, end: Map<number, any> }} at @param {any} n
 */
function around(source, at, { start, end }) {
	for (;;) {
		if (at.end.has(start)) start = at.end.get(start).start;
		else if (/[\s(]/.test(source[start - 1] ?? '')) start--;
		else break;
	}
	for (;;) {
		if (at.start.has(end)) end = at.start.get(end).end;
		else if (/[\s)]/.test(source[end] ?? '')) end++;
		else break;
	}
	return { start, end };
}

/**
 * The spans of the parenthesized expressions around the node `n`, the child `key` of `parent`. ESTree has
 * no nodes for them. The parentheses that belong to the syntax of the parent are left out: those of
 * arguments, `import()`, parameters, the heads of statements and the key of an each block.
 * @param {string} source
 * @param {{ start: Map<number, any>, end: Map<number, any> }} at the comments by their positions
 * @param {any} n @param {any} parent @param {string} key
 */
function parentheses(source, at, n, parent, key) {
	/** @type {Array<{ start: number, end: number }>} */
	const pairs = [];
	if (!EXPRESSION.test(n.type) || ['params', 'param', 'parameters'].includes(key)) return pairs;
	for (let { start, end } = n; ; ) {
		for (;;) {
			if (at.end.has(start)) start = at.end.get(start).start;
			else if (/\s/.test(source[start - 1] ?? '')) start--;
			else break;
		}
		for (;;) {
			if (at.start.has(end)) end = at.start.get(end).end;
			else if (/\s/.test(source[end] ?? '')) end++;
			else break;
		}
		if (source[start - 1] !== '(' || source[end] !== ')') break;
		pairs.push({ start: --start, end: ++end });
	}
	const head = (key === 'test' && /^(If|While|DoWhile)Statement$/.test(parent.type)) || key === 'discriminant' || (key === 'key' && parent.type === 'EachBlock');
	const call = /^(Call|New|Import)Expression$/.test(parent.type) && key !== 'callee' && pairs.at(-1)?.end === parent.end;
	if (head || call) pairs.pop();
	return pairs;
}

/**
 * The comments, the spans of the nodes and of the parenthesized expressions, and the literals of the
 * JavaScript of a component (`JsFacts`).
 * A comment between the attributes of a start tag is not JavaScript (attr.syntax.comments).
 * @param {string} source
 */
export function jsFacts(source) {
	const ast = /** @type {any} */ (parse(source, { modern: true }));
	const cp = cpMap(source);
	const span = (/** @type {any} */ n) => ({ start: cp[n.start], stop: cp[n.end] });
	/** @type {any[]} */
	const nodes = [];
	/** @type {any[]} */
	const parens = [];
	/** @type {any[]} */
	const literals = [];
	/** @type {any[]} */
	const tags = [];
	const at = { start: new Map(), end: new Map() };
	for (const c of ast.comments ?? []) at.start.set(c.start, c), at.end.set(c.end, c);
	/** The expression tags of `this` attributes, which are not among the attributes. @type {any[]} */
	const braces = [];
	/** Whether `n` is the node that the parser makes for the text in `this="text"`. */
	const isText = (/** @type {any} */ n) => n.type === 'Literal' && typeof n.value === 'string' && n.raw !== source.slice(n.start, n.end);
	const walk = (/** @type {any} */ n, /** @type {any} */ parent, /** @type {string} */ key) => {
		if (Array.isArray(n)) return n.forEach((x) => walk(x, parent, key));
		if (!n || typeof n !== 'object') return;
		if (typeof n.type === 'string') {
			if (TEMPLATE_NODE.test(n.type)) {
				const that = n.type === 'SvelteElement' ? n.tag : n.type === 'SvelteComponent' ? n.expression : null;
				if (that && !isText(that)) braces.push(around(source, at, that));
				if (n.attributes && n.fragment) tags.push({ start: n.start, end: n.fragment.nodes[0]?.start ?? n.end, attributes: n.attributes });
			} else if (typeof n.start === 'number' && n.type !== 'Program' && !isText(n)) {
				nodes.push(span(n));
				parens.push(...parentheses(source, at, n, parent, key).map(span));
				if (n.type === 'TemplateElement') {
					if (typeof n.value.cooked === 'string') literals.push({ kind: 'template', value: n.value.cooked.toWellFormed(), span: span(n) });
				} else if (n.type === 'Literal') {
					const kind = typeof n.value === 'string' ? 'string' : n.regex ? 'regexp' : 'other';
					literals.push({ kind, value: (kind === 'string' ? n.value : source.slice(n.start, n.end)).toWellFormed(), span: span(n) });
				}
			}
		}
		for (const [k, v] of Object.entries(n)) if (!['metadata', 'loc', 'parent', 'leadingComments', 'trailingComments'].includes(k)) walk(v, n, k);
	};
	walk([ast.module?.content, ast.instance?.content, ast.fragment], ast, '');
	const comments = (ast.comments ?? [])
		.filter((/** @type {any} */ c) => !tags.some((t) => t.start < c.start && c.end <= t.end && ![...t.attributes, ...braces].some((/** @type {any} */ a) => a.start <= c.start && c.end <= a.end)))
		.sort((/** @type {any} */ a, /** @type {any} */ b) => a.start - b.start)
		.map((/** @type {any} */ c) => ({ data: source.slice(c.start + 2, c.type === 'Block' ? c.end - 2 : c.end), span: span(c) }));
	return { comments, nodes, parens, literals };
}

/** A bidirectional control character, or a character reference that can be one. */
const BIDI = /[\u202a-\u202e\u2066-\u2069]|&#(?:x0*20(?:2[a-e]|6[6-9])|0*8(?:23[4-8]|29[4-7]));?/i;

/**
 * Whether `check-ignores` is the function that decides the warnings of a component: it has a
 * `svelte-ignore` comment (sec-svelte-ignore) or a bidirectional control character
 * (sec-text-warnings), and the reference parser gives the syntax of its JavaScript.
 * @param {string} source
 */
export function decidedByIgnores(source) {
	if (!source.includes('svelte-ignore') && !BIDI.test(source)) return false;
	try {
		jsFacts(source);
		return true;
	} catch {
		return false;
	}
}
