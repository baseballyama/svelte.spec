/**
 * The bodies of the easing functions as terms: read from the source of the reference
 * (node_modules/svelte/src/easing/index.js) and from the tables of the specification
 * (spec/21-stdlib-motion/01-easing.md), in the notation in which `svelte-model easing-double`
 * prints the terms of SvelteStdlib/Pkg21StdlibMotion01Tables.lean. The generator
 * 21-stdlib-motion-01.js compares the two, so the Lean transcriptions cannot drift.
 *
 * Normalizations (each by the definition of the construct in ECMA-262):
 *   x *= e, x -= e, x /= e, --x, x--;   x = x op e (the result of the postfix form is not used)
 *   return c ? a : b                    if (c) return a; return b
 *   if (c) return a; else return b      if (c) return a; return b
 *   Math.pow(a, b)                      a ** b
 */
import { parse, parseExpressionAt } from 'acorn';

const OPS = /** @type {Record<string, string>} */ ({ '+': 'add', '-': 'sub', '*': 'mul', '/': 'div' });

/** A numeric literal as the decimal digits x 10^-places, without trailing zeros. */
function lit(/** @type {string} */ raw) {
	const m = /^(\d*)(?:\.(\d*))?(?:e([+-]?\d+))?$/i.exec(raw);
	if (!m) throw new Error(`unsupported literal ${raw}`);
	let digits = BigInt(m[1] + (m[2] ?? '') || '0');
	let places = (m[2] ?? '').length - Number(m[3] ?? 0);
	while (places > 0 && digits % 10n === 0n) (digits /= 10n), places--;
	if (places < 0) throw new Error(`unsupported literal ${raw}`);
	return `(lit ${digits} ${places})`;
}

/** @returns {string} */
export function expr(/** @type {any} */ n, unused = false) {
	const q = (/** @type {string} */ s) => JSON.stringify(s);
	switch (n.type) {
		case 'ParenthesizedExpression':
			return expr(n.expression);
		case 'Literal':
			return lit(n.raw);
		case 'Identifier':
			return n.name === 'PI' ? 'pi' : `(var ${q(n.name)})`;
		case 'MemberExpression':
			if (n.object.name === 'Math' && n.property.name === 'PI') return 'pi';
			break;
		case 'UnaryExpression':
			if (n.operator === '-') return `(neg ${expr(n.argument)})`;
			if (n.operator === '+') return `(plus ${expr(n.argument)})`;
			break;
		case 'BinaryExpression':
			if (n.operator === '**') return `(pow ${expr(n.left)} ${expr(n.right)})`;
			if (OPS[n.operator]) return `(${OPS[n.operator]} ${expr(n.left)} ${expr(n.right)})`;
			break;
		case 'AssignmentExpression': {
			const op = OPS[n.operator.slice(0, -1)];
			if (op) return `(assign ${q(n.left.name)} (${op} ${expr(n.left)} ${expr(n.right)}))`;
			break;
		}
		case 'UpdateExpression':
			// the value of a postfix `x--` is the old one: accepted only as a statement, where it is not used
			if (n.operator === '--' && (n.prefix || unused)) return `(assign ${q(n.argument.name)} (sub ${expr(n.argument)} (lit 1 0)))`;
			break;
		case 'CallExpression':
			if (n.callee.type === 'MemberExpression' && n.callee.object.name === 'Math') {
				const args = n.arguments.map((/** @type {any} */ a) => expr(a));
				if (n.callee.property.name === 'pow') return `(pow ${args.join(' ')})`;
				return `(math .${n.callee.property.name} ${args.join(' ')})`;
			}
			if (n.callee.type === 'Identifier') return `(call ${q(n.callee.name)} ${n.arguments.map((/** @type {any} */ a) => expr(a)).join(' ')})`;
	}
	throw new Error(`unsupported expression ${n.type} ${n.operator ?? ''}`);
}

/** @returns {string} */
function cond(/** @type {any} */ n) {
	if (n.type === 'LogicalExpression' && n.operator === '||') return `(or ${cond(n.left)} ${cond(n.right)})`;
	if (n.type === 'BinaryExpression' && n.operator === '<') return `(lt ${expr(n.left)} ${expr(n.right)})`;
	if (n.type === 'BinaryExpression' && n.operator === '===') return `(seq ${expr(n.left)} ${expr(n.right)})`;
	throw new Error(`unsupported condition ${n.type} ${n.operator ?? ''}`);
}

/** @returns {string[]} */
function returned(/** @type {any} */ n) {
	if (n.type !== 'ConditionalExpression') return [`(ret ${expr(n)})`];
	return [`(ifRet ${cond(n.test)} ${expr(n.consequent)})`, ...returned(n.alternate)];
}

/** @returns {string[]} */
function statement(/** @type {any} */ s) {
	switch (s.type) {
		case 'VariableDeclaration':
			return s.declarations.map((/** @type {any} */ d) => `(let_ ${JSON.stringify(d.id.name)} ${expr(d.init)})`);
		case 'ReturnStatement':
			return returned(s.argument);
		case 'ExpressionStatement':
			if (s.expression.type === 'UpdateExpression' || s.expression.type === 'AssignmentExpression') return [`(eff ${expr(s.expression, true)})`];
			break;
		case 'IfStatement':
			if (s.consequent.type === 'ReturnStatement')
				return [`(ifRet ${cond(s.test)} ${expr(s.consequent.argument)})`, ...(s.alternate ? statement(s.alternate) : [])];
	}
	throw new Error(`unsupported statement ${s.type}`);
}

/** The exported functions of the source of the reference, name -> statements. */
export function sourceTerms(/** @type {string} */ code) {
	/** @type {Record<string, string[]>} */
	const out = {};
	const program = /** @type {any} */ (parse(code, { ecmaVersion: 'latest', sourceType: 'module' }));
	for (const n of program.body) {
		if (n.type !== 'ExportNamedDeclaration' || n.declaration?.type !== 'FunctionDeclaration') throw new Error(`unsupported ${n.type}`);
		const f = n.declaration;
		if (f.params.length !== 1 || f.params[0].name !== 't') throw new Error('unsupported parameters');
		out[f.id.name] = f.body.body.flatMap(statement);
	}
	return out;
}

const js = (/** @type {string} */ s) => /** @type {any} */ (parseExpressionAt(s, 0, { ecmaVersion: 'latest' }));

/** One cell of the tables of the clause: `let`, `if ...:` and `otherwise` around expressions. */
function cell(/** @type {string} */ text) {
	/** @type {string[]} */
	const out = [];
	let rest = text.trim();
	/** @type {RegExpExecArray | null} */
	let m;
	while (rest) {
		if ((m = /^(?:otherwise )?(?:let|and) `(\w+) = ([^`]*)`(?:; |: | (?=and ))/.exec(rest))) out.push(`(let_ "${m[1]}" ${expr(js(m[2]))})`);
		else if ((m = /^(?:otherwise )?if ((?:`[^`]*`(?: or )?)+): `([^`]*)`; /.exec(rest))) {
			const c = [...m[1].matchAll(/`([^`]*)`/g)].map((x) => cond(js(x[1])));
			out.push(`(ifRet ${c.reduce((a, b) => `(or ${a} ${b})`)} ${expr(js(m[2]))})`);
		} else if ((m = /^(?:otherwise )?`([^`]*)`$/.exec(rest))) out.push(`(ret ${expr(js(m[1]))})`);
		else throw new Error(`unsupported table cell: ${rest}`);
		rest = rest.slice(m[0].length);
	}
	return out;
}

/** The functions of the tables of the clause sec-svelte-easing, name -> statements. */
export function specTerms(/** @type {string} */ markdown) {
	/** @type {Record<string, string[]>} */
	const out = {};
	if (!/`linear\(t\)` MUST return \*t\*\./.test(markdown)) throw new Error('lib.easing.linear has changed');
	out.linear = ['(ret (var "t"))'];
	const t2 = /`bounceOut\(t\)` is defined piecewise with `t2 = ([^`]*)`:/.exec(markdown);
	if (!t2) throw new Error('the definition of bounceOut has changed');
	const bounce = [`(let_ "t2" ${expr(js(t2[1]))})`];
	for (const line of markdown.split('\n')) {
		const m = /^\| (\S.*?) \| (.*) \|$/.exec(line);
		if (!m || m[2] === 'Result' || m[2] === 'see below') continue;
		if (/^`\w+`$/.test(m[1])) out[m[1].slice(1, -1)] = cell(m[2]);
		else if (m[1] === 'otherwise') bounce.push(`(ret ${expr(js(m[2].slice(1, -1)))})`);
		else bounce.push(`(ifRet ${cond(js(m[1].slice(1, -1)))} ${expr(js(m[2].slice(1, -1)))})`);
	}
	out.bounceOut = bounce;
	return out;
}
