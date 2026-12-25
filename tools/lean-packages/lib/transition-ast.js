/**
 * The functions of src/transition/index.js of the reference as terms, in the notation in which
 * `svelte-model transition-config` prints the terms of
 * SvelteRender/Pkg21StdlibMotion03Source.lean (which is Lean syntax). The generator
 * 21-stdlib-motion-03.js compares the two, so the Lean transcription cannot drift.
 *
 * Normalizations (each by the definition of the construct in ECMA-262):
 *   `a${x}b`            cat (cat "a" x) "b", without empty strings after the first
 *   x += e              x = x + e
 *   the default `(d) => Math.sqrt(d) * 30` of crossfade is the function crossfade_duration
 * The helpers split_css_unit, css_dimension and assign, and the statement of the runtime warning of
 * slide, are definitions of the model; their source text is compared with the text here.
 */
import { parse } from 'acorn';
import { sourceTerms } from './easing-ast.js';

const q = (/** @type {string} */ s) => JSON.stringify(s);
const squeeze = (/** @type {string} */ s) => s.replace(/\/\*\*[\s\S]*?\*\//g, '').replace(/\s+/g, ' ').trim();

/** The text of the helpers, without comments and with single spaces. */
const HELPERS = /** @type {Record<string, string>} */ ({
	split_css_unit:
		"function split_css_unit(value) { const split = typeof value === 'string' && value.match(/^\\s*(-?[\\d.]+)([^\\s]*)\\s*$/); return split ? [parseFloat(split[1]), split[2] || 'px'] : [ (value), 'px']; }",
	css_dimension: "function css_dimension(property, value, t) { return Number.isNaN(value) ? '' : `${property}: ${t * value}px;`; }",
	assign: 'function assign(tar, src) { // @ts-ignore for (const k in src) tar[k] = src[k]; return (tar); }'
});
const WARNING =
	'if (DEV && !slide_warning && /(contents|inline|table)/.test(style.display)) { slide_warning = true; Promise.resolve().then(() => (slide_warning = false)); w.transition_slide_display(style.display); }';
const DURATION = '(d) => Math.sqrt(d) * 30';
const MERGE = 'assign(assign({}, defaults), params)';

/** The regular expression of split_css_unit, without its groups. */
export const UNIT_RE = '^\\s*-?[\\d.]+[^\\s]*\\s*$';

const OPS = /** @type {Record<string, string>} */ ({ '+': 'add', '-': 'sub', '*': 'mul', '/': 'div', '===': 'seq', '!==': 'sne' });

/** The terms of the functions, name -> term, and of the easing defaults, name -> statements. */
export function transitionTerms(/** @type {string} */ code) {
	const text = (/** @type {any} */ n) => squeeze(code.slice(n.start, n.end));
	const program = /** @type {any} */ (parse(code, { ecmaVersion: 'latest', sourceType: 'module' }));
	/** @type {Set<string>} */
	const own = new Set();

	/** @returns {string} */
	function expr(/** @type {any} */ n) {
		const fail = () => {
			throw new Error(`unsupported expression ${n.type}: ${text(n)}`);
		};
		switch (n.type) {
			case 'Literal':
				if (typeof n.value === 'string') return `(.str ${q(n.value)})`;
				if (Number.isInteger(n.value)) return `(.lit ${n.value} 0)`;
				return fail();
			case 'Identifier':
				if (n.name === 'undefined') return '.undef';
				return own.has(n.name) ? `(.fn ${q(n.name)})` : `(.var ${q(n.name)})`;
			case 'ArrayExpression':
				return `(.strs [${n.elements.map((/** @type {any} */ e) => (typeof e.value === 'string' ? q(e.value) : fail())).join(', ')}])`;
			case 'TemplateLiteral': {
				let out = `(.str ${q(n.quasis[0].value.cooked)})`;
				n.expressions.forEach((/** @type {any} */ e, /** @type {number} */ i) => {
					out = `(.cat ${out} ${expr(e)})`;
					const s = n.quasis[i + 1].value.cooked;
					if (s) out = `(.cat ${out} (.str ${q(s)}))`;
				});
				return out;
			}
			case 'UnaryExpression':
				return n.operator === '+' ? `(.plus ${expr(n.argument)})` : fail();
			case 'BinaryExpression':
				if (n.left.type === 'UnaryExpression' && n.left.operator === 'typeof')
					return n.operator === '===' && n.right.value === 'function' ? `(.isFn ${expr(n.left.argument)})` : fail();
				return OPS[n.operator] ? `(.${OPS[n.operator]} ${expr(n.left)} ${expr(n.right)})` : fail();
			case 'ConditionalExpression':
				return `(.cond ${expr(n.test)} ${expr(n.consequent)} ${expr(n.alternate)})`;
			case 'MemberExpression':
				if (!n.computed) return `(.mem ${expr(n.object)} ${q(n.property.name)})`;
				if (typeof n.property.value === 'number') return `(.item ${expr(n.object)} ${n.property.value})`;
				return `(.memAt ${expr(n.object)} ${expr(n.property)})`;
			case 'CallExpression': {
				const args = n.arguments;
				const c = n.callee;
				if (c.type === 'Identifier') {
					if (c.name === 'getComputedStyle' && args.length === 1) return `(.computedStyle ${expr(args[0])})`;
					if ((c.name === 'parseFloat' || c.name === 'parseInt') && args.length === 1) return `(.${c.name} ${expr(args[0])})`;
					if (c.name === 'css_dimension') return `(.dim ${args.map(expr).join(' ')})`;
					if (c.name === 'duration' && args.length === 1) return `(.call ${expr(c)} ${expr(args[0])})`;
					return fail();
				}
				if (c.type !== 'MemberExpression' || c.computed) return fail();
				const m = c.property.name;
				if (c.object.name === 'Math') return (m === 'min' && args.length === 2) || (m === 'sqrt' && args.length === 1) ? `(.${m} ${args.map(expr).join(' ')})` : fail();
				if (m === 'getBoundingClientRect' && !args.length) return `(.boundingRect ${expr(c.object)})`;
				if (m === 'getTotalLength' && !args.length) return `(.totalLength ${expr(c.object)})`;
				if (m === 'toUpperCase' && !args.length) return `(.upper ${expr(c.object)})`;
				if (m === 'slice' && args.length === 1 && args[0].value === 1) return `(.slice1 ${expr(c.object)})`;
				if (m === 'map' && args[0].type === 'ArrowFunctionExpression') return `(.mapS ${q(args[0].params[0].name)} ${expr(args[0].body)} ${expr(c.object)})`;
			}
		}
		return fail();
	}

	/** @returns {string} */
	function block(/** @type {any[]} */ list) {
		if (!list.length) return '.done';
		const [s, ...r] = list;
		if (s.type === 'VariableDeclaration') {
			const [d, ...more] = s.declarations;
			const rest = () => block(more.length ? [{ ...s, declarations: more }, ...r] : r);
			if (d.id.type === 'ArrayPattern') {
				if (d.init.callee?.name !== 'split_css_unit') throw new Error(`unsupported ${text(s)}`);
				return `(.split ${d.id.elements.map((/** @type {any} */ e) => q(e.name)).join(' ')} ${expr(d.init.arguments[0])}\n${rest()})`;
			}
			return `(.let_ ${q(d.id.name)} ${expr(d.init)}\n${rest()})`;
		}
		if (s.type === 'IfStatement') {
			if (text(s) === WARNING) return `(.warnDisplay\n${block(r)})`;
			const branch = (/** @type {any} */ b) => (b ? block(b.type === 'BlockStatement' ? b.body : [b]) : '.done');
			return `(.ifs ${expr(s.test)}\n${branch(s.consequent)}\n${branch(s.alternate)}\n${block(r)})`;
		}
		if (s.type === 'ExpressionStatement' && s.expression.type === 'AssignmentExpression') {
			const { operator, left, right } = s.expression;
			if (operator === '=') return `(.set ${q(left.name)} ${expr(right)}\n${block(r)})`;
			if (operator === '+=') return `(.set ${q(left.name)} (.add ${expr(left)} ${expr(right)})\n${block(r)})`;
		}
		if (s.type === 'ReturnStatement' && s.argument.type === 'ObjectExpression') {
			const props = s.argument.properties.map((/** @type {any} */ p) => {
				if (p.type !== 'Property' || p.computed || p.kind !== 'init') throw new Error(`unsupported ${text(p)}`);
				const v = p.value;
				const rhs = v.type === 'ArrowFunctionExpression' ? `.arrow [${v.params.map((/** @type {any} */ x) => q(x.name)).join(', ')}] ${expr(v.body)}` : `.ex ${expr(v)}`;
				return `(${q(p.key.name)}, ${rhs})`;
			});
			return `(.ret [${props.join(',\n')}])`;
		}
		throw new Error(`unsupported statement ${text(s)}`);
	}

	/** The destructured parameters. */
	function params(/** @type {any} */ pattern) {
		return pattern.properties
			.map((/** @type {any} */ p) => {
				if (p.type !== 'Property' || p.computed || p.key.type !== 'Identifier') throw new Error(`unsupported ${text(p)}`);
				if (p.value.type === 'Identifier') return `(${q(p.key.name)}, .undef)`;
				if (p.value.left.name !== p.key.name) throw new Error(`unsupported ${text(p)}`);
				const d = text(p.value.right) === DURATION ? '(.fn "crossfade_duration")' : expr(p.value.right);
				return `(${q(p.key.name)}, ${d})`;
			})
			.join(', ');
	}
	const term = (/** @type {string} */ ps, /** @type {any[]} */ body) => `{ params := [${ps}],\n  body := ${block(body)} }`;

	/** @type {Record<string, string>} */
	const functions = {};
	let easings = '';
	for (const n of program.body) {
		if (n.type === 'ImportDeclaration') continue;
		if (n.type === 'VariableDeclaration') {
			if (text(n) === 'var slide_warning = false;') continue;
			if (text(n) !== 'const linear = (x) => x;') throw new Error(`unsupported ${text(n)}`);
			own.add('linear');
			easings += 'export function linear(t) { return t; }\n';
			continue;
		}
		const f = n.type === 'ExportNamedDeclaration' ? n.declaration : n;
		if (f.type !== 'FunctionDeclaration') throw new Error(`unsupported ${text(n)}`);
		if (f.id.name in HELPERS) {
			if (text(f) !== HELPERS[f.id.name]) throw new Error(`${f.id.name} has changed:\n${text(f)}`);
		} else if (n === f) {
			own.add(f.id.name);
			easings += `export ${code.slice(f.start, f.end)}\n`;
		} else if (f.id.name === 'crossfade') {
			const inner = f.body.body.find((/** @type {any} */ s) => s.type === 'FunctionDeclaration' && s.id.name === 'crossfade');
			if (inner.params.map((/** @type {any} */ p) => p.name).join() !== 'from_node,node,params') throw new Error('crossfade has changed');
			const [first, ...body] = inner.body.body;
			const d = first.declarations[0];
			if (first.declarations.length !== 1 || text(d.init) !== MERGE) throw new Error('crossfade has changed');
			functions.crossfade = term(params(d.id), body);
		} else {
			const [node, p] = f.params;
			if (f.params.length !== 2 || node.name !== 'node' || p.type !== 'AssignmentPattern' || text(p.right) !== '{}') throw new Error(`the parameters of ${f.id.name} have changed`);
			functions[f.id.name] = term(params(p.left), f.body.body);
		}
	}
	easings += `export function crossfade_duration(t) { return ${DURATION.replace('(d) => ', '').replace('(d)', '(t)')}; }\n`;
	return { functions, own: sourceTerms(easings) };
}
