// Parser for the grammar notation of CONTRIBUTING.md section 5.
//
//   Name ::= expression            (continuation lines are indented)
//   "lit"  i"lit"  [a-z\n\u{FEFF}]  [^<{]  .
//   e1 e2   e1 / e2   ( e )   e?  e*  e+   &e  !e   @External
//   $name:e (capture)   $=name (back-reference)
//
// The result is a list of productions, each with an expression AST.

/**
 * @typedef {{ file: string, line: number, column: number }} Loc
 *
 * @typedef {(
 *   | { type: 'choice', alts: Expr[], loc: Loc }
 *   | { type: 'seq', items: Expr[], loc: Loc }
 *   | { type: 'opt' | 'star' | 'plus' | 'and' | 'not', expr: Expr, loc: Loc }
 *   | { type: 'capture', name: string, expr: Expr, loc: Loc }
 *   | { type: 'backref', name: string, loc: Loc }
 *   | { type: 'ref', name: string, loc: Loc }
 *   | { type: 'ext', name: string, loc: Loc }
 *   | { type: 'lit', value: string, cps: number[], ci: boolean, loc: Loc }
 *   | { type: 'class', negated: boolean, ranges: Array<[number, number]>, source: string, loc: Loc }
 *   | { type: 'any', loc: Loc }
 * )} Expr
 *
 * @typedef {{ name: string, expr: Expr, loc: Loc, source: string }} Production
 */

export class GrammarSyntaxError extends Error {
	/**
	 * @param {string} message
	 * @param {Loc} loc
	 */
	constructor(message, loc) {
		super(`${loc.file}:${loc.line}:${loc.column}: ${message}`);
		this.loc = loc;
		this.bare = message;
	}
}

const NAME_START = /[A-Za-z_]/;
const NAME_CHAR = /[A-Za-z0-9_]/;

/**
 * Parse the text of one `grammar` block. Syntax errors are pushed to `errors`
 * (one per faulty production) when given, and thrown otherwise.
 * @param {string} text block contents (without fences)
 * @param {string} file file name for messages
 * @param {number} firstLine 1-based line number of the first content line
 * @param {GrammarSyntaxError[]} [errors]
 * @returns {Production[]}
 */
export function parseGrammarBlock(text, file, firstLine, errors) {
	const lines = text.split(/\r?\n/);
	/** @type {Array<{ lines: Array<{ text: string, line: number }> }>} */
	const groups = [];

	for (let i = 0; i < lines.length; i++) {
		const raw = lines[i];
		const line = firstLine + i;
		if (raw.trim() === '') continue;
		if (/^[ \t]/.test(raw)) {
			const current = groups.at(-1);
			if (!current) {
				const err = new GrammarSyntaxError(
					'continuation line without a preceding production (productions start in column 1)',
					{ file, line, column: 1 }
				);
				if (!errors) throw err;
				errors.push(err);
				continue;
			}
			current.lines.push({ text: raw, line });
		} else {
			groups.push({ lines: [{ text: raw, line }] });
		}
	}

	/** @type {Production[]} */
	const productions = [];
	for (const g of groups) {
		try {
			productions.push(parseProduction(g.lines, file));
		} catch (e) {
			if (!errors || !(e instanceof GrammarSyntaxError)) throw e;
			errors.push(e);
		}
	}
	return productions;
}

/**
 * @param {Array<{ text: string, line: number }>} lines
 * @param {string} file
 * @returns {Production}
 */
function parseProduction(lines, file) {
	// Join the lines, remembering where each character came from.
	let src = '';
	/** @type {number[]} */
	const lineAt = [];
	/** @type {number[]} */
	const colAt = [];
	for (let k = 0; k < lines.length; k++) {
		const { text, line } = lines[k];
		for (let c = 0; c < text.length; c++) {
			lineAt.push(line);
			colAt.push(c + 1);
		}
		src += text;
		if (k < lines.length - 1) {
			lineAt.push(line);
			colAt.push(text.length + 1);
			src += '\n';
		}
	}
	lineAt.push(lines.at(-1)?.line ?? 0);
	colAt.push((lines.at(-1)?.text.length ?? 0) + 1);

	/** @param {number} i */
	const loc = (i) => ({ file, line: lineAt[i], column: colAt[i] });

	const tokens = tokenize(src, loc);
	let p = 0;

	const peek = () => tokens[p];
	const next = () => tokens[p++];

	/** @param {string} what */
	const expectFail = (what) => {
		const t = peek();
		throw new GrammarSyntaxError(
			`expected ${what} but found ${t.type === 'eof' ? 'end of production' : `'${t.text}'`}`,
			t.loc
		);
	};

	const head = next();
	if (head.type !== 'name') {
		throw new GrammarSyntaxError(`a production must start with a nonterminal name`, head.loc);
	}
	if (peek().type !== '::=') expectFail("'::='");
	next();

	/** @returns {Expr} */
	function parseChoice() {
		const start = peek().loc;
		const alts = [parseSeq()];
		while (peek().type === '/') {
			next();
			alts.push(parseSeq());
		}
		return alts.length === 1 ? alts[0] : { type: 'choice', alts, loc: start };
	}

	/** @returns {Expr} */
	function parseSeq() {
		const start = peek().loc;
		/** @type {Expr[]} */
		const items = [];
		while (true) {
			const t = peek();
			if (t.type === 'eof' || t.type === '/' || t.type === ')') break;
			items.push(parsePrefix());
		}
		if (items.length === 0) expectFail('an expression');
		return items.length === 1 ? items[0] : { type: 'seq', items, loc: start };
	}

	/** @returns {Expr} */
	function parsePrefix() {
		const t = peek();
		if (t.type === '&' || t.type === '!') {
			next();
			const expr = parsePrefix();
			return { type: t.type === '&' ? 'and' : 'not', expr, loc: t.loc };
		}
		if (t.type === 'capture') {
			// `$name:` binds like `&`/`!`: it applies to the following prefix/suffix expression
			next();
			const expr = parsePrefix();
			return { type: 'capture', name: t.text.slice(1, -1), expr, loc: t.loc };
		}
		return parseSuffix();
	}

	/** @returns {Expr} */
	function parseSuffix() {
		let expr = parsePrimary();
		let applied = 0;
		while (true) {
			const t = peek();
			if (t.type === '?' || t.type === '*' || t.type === '+') {
				next();
				if (applied++ > 0) {
					throw new GrammarSyntaxError(
						`stacked repetition operators ('${t.text}' after another operator) are not allowed; use parentheses`,
						t.loc
					);
				}
				expr = {
					type: t.type === '?' ? 'opt' : t.type === '*' ? 'star' : 'plus',
					expr,
					loc: t.loc
				};
			} else {
				break;
			}
		}
		return expr;
	}

	/** @returns {Expr} */
	function parsePrimary() {
		const t = next();
		switch (t.type) {
			case 'name':
				if (peek().type === '::=') {
					throw new GrammarSyntaxError(
						`'${t.text} ::=' inside a production: start each production on its own line in column 1`,
						t.loc
					);
				}
				return { type: 'ref', name: t.text, loc: t.loc };
			case 'ext':
				return { type: 'ext', name: t.text.slice(1), loc: t.loc };
			case 'backref':
				return { type: 'backref', name: t.text.slice(2), loc: t.loc };
			case 'lit':
			case 'ilit':
				return {
					type: 'lit',
					value: /** @type {string} */ (t.value),
					cps: Array.from(/** @type {string} */ (t.value), (c) => /** @type {number} */ (c.codePointAt(0))),
					ci: t.type === 'ilit',
					loc: t.loc
				};
			case 'class':
				return {
					type: 'class',
					negated: /** @type {any} */ (t).negated,
					ranges: /** @type {any} */ (t).ranges,
					source: t.text,
					loc: t.loc
				};
			case '.':
				return { type: 'any', loc: t.loc };
			case '(': {
				const expr = parseChoice();
				if (peek().type !== ')') expectFail("')'");
				next();
				return expr;
			}
			default:
				p--;
				expectFail('an expression');
				throw new Error('unreachable');
		}
	}

	const expr = parseChoice();
	if (peek().type !== 'eof') expectFail("'/', an expression or the end of the production");

	return {
		name: head.text,
		expr,
		loc: head.loc,
		source: lines.map((l) => l.text).join('\n')
	};
}

/**
 * @typedef {{ type: string, text: string, loc: Loc, value?: string, negated?: boolean, ranges?: Array<[number, number]> }} Token
 */

/**
 * @param {string} src
 * @param {(i: number) => Loc} loc
 * @returns {Token[]}
 */
function tokenize(src, loc) {
	/** @type {Token[]} */
	const tokens = [];
	let i = 0;

	while (i < src.length) {
		const c = src[i];
		if (c === ' ' || c === '\t' || c === '\n' || c === '\r') {
			i++;
			continue;
		}
		const start = i;

		if (src.startsWith('::=', i)) {
			tokens.push({ type: '::=', text: '::=', loc: loc(i) });
			i += 3;
			continue;
		}

		if (c === 'i' && src[i + 1] === '"') {
			const { value, end } = readString(src, i + 1, loc);
			tokens.push({ type: 'ilit', text: src.slice(start, end), value, loc: loc(start) });
			i = end;
			continue;
		}

		if (NAME_START.test(c)) {
			while (i < src.length && NAME_CHAR.test(src[i])) i++;
			tokens.push({ type: 'name', text: src.slice(start, i), loc: loc(start) });
			continue;
		}

		if (c === '@') {
			i++;
			if (!NAME_START.test(src[i] ?? '')) {
				throw new GrammarSyntaxError(`expected an external nonterminal name after '@'`, loc(start));
			}
			while (i < src.length && NAME_CHAR.test(src[i])) i++;
			tokens.push({ type: 'ext', text: src.slice(start, i), loc: loc(start) });
			continue;
		}

		if (c === '$') {
			i++;
			const backref = src[i] === '=';
			if (backref) i++;
			if (!NAME_START.test(src[i] ?? '')) {
				throw new GrammarSyntaxError(
					`expected a capture name after '${backref ? '$=' : '$'}' ($name:e captures, $=name matches the captured text)`,
					loc(start)
				);
			}
			while (i < src.length && NAME_CHAR.test(src[i])) i++;
			if (backref) {
				tokens.push({ type: 'backref', text: src.slice(start, i), loc: loc(start) });
				continue;
			}
			if (src[i] !== ':') {
				throw new GrammarSyntaxError(
					`expected ':' after capture name ${src.slice(start, i)} (write $name:e to capture, $=name to match)`,
					loc(i)
				);
			}
			i++;
			tokens.push({ type: 'capture', text: src.slice(start, i), loc: loc(start) });
			continue;
		}

		if (c === '"') {
			const { value, end } = readString(src, i, loc);
			tokens.push({ type: 'lit', text: src.slice(start, end), value, loc: loc(start) });
			i = end;
			continue;
		}

		if (c === '[') {
			const { negated, ranges, end } = readClass(src, i, loc);
			tokens.push({ type: 'class', text: src.slice(start, end), negated, ranges, loc: loc(start) });
			i = end;
			continue;
		}

		if ('/()?*+&!.'.includes(c)) {
			tokens.push({ type: c, text: c, loc: loc(start) });
			i++;
			continue;
		}

		if (c === ':' || c === '=' || c === '|') {
			throw new GrammarSyntaxError(
				`unexpected '${c}' (use '::=' to define and '/' for ordered choice)`,
				loc(start)
			);
		}
		if (c === "'") {
			throw new GrammarSyntaxError(`literals use double quotes: "text"`, loc(start));
		}
		throw new GrammarSyntaxError(`unexpected character '${c}'`, loc(start));
	}

	tokens.push({ type: 'eof', text: '', loc: loc(src.length) });
	return tokens;
}

/**
 * Read an escape sequence starting at the backslash.
 * @param {string} src
 * @param {number} i index of '\'
 * @param {string} allowed characters that may be escaped literally
 * @param {(i: number) => Loc} loc
 * @returns {{ cp: number, end: number }}
 */
function readEscape(src, i, allowed, loc) {
	const e = src[i + 1];
	switch (e) {
		case 'n':
			return { cp: 0x0a, end: i + 2 };
		case 't':
			return { cp: 0x09, end: i + 2 };
		case 'r':
			return { cp: 0x0d, end: i + 2 };
		case 'f':
			return { cp: 0x0c, end: i + 2 };
		case 'u': {
			const m = /^\\u\{([0-9A-Fa-f]{1,6})\}/.exec(src.slice(i));
			if (!m) throw new GrammarSyntaxError(`malformed escape, expected \\u{XXXX}`, loc(i));
			const cp = parseInt(m[1], 16);
			if (cp > 0x10ffff) throw new GrammarSyntaxError(`code point out of range: ${m[0]}`, loc(i));
			return { cp, end: i + m[0].length };
		}
		default:
			if (e !== undefined && allowed.includes(e)) {
				return { cp: /** @type {number} */ (e.codePointAt(0)), end: i + 2 };
			}
			throw new GrammarSyntaxError(
				`unknown escape '\\${e ?? ''}' (allowed: \\n \\t \\r \\f \\u{XXXX} ${[...allowed].map((c) => '\\' + c).join(' ')})`,
				loc(i)
			);
	}
}

/**
 * @param {string} src
 * @param {number} i index of opening quote
 * @param {(i: number) => Loc} loc
 */
function readString(src, i, loc) {
	const start = i;
	i++;
	let value = '';
	while (true) {
		if (i >= src.length || src[i] === '\n') {
			throw new GrammarSyntaxError('unterminated literal', loc(start));
		}
		const c = src[i];
		if (c === '"') return { value, end: i + 1 };
		if (c === '\\') {
			const { cp, end } = readEscape(src, i, '\\"', loc);
			value += String.fromCodePoint(cp);
			i = end;
			continue;
		}
		const cp = /** @type {number} */ (src.codePointAt(i));
		value += String.fromCodePoint(cp);
		i += cp > 0xffff ? 2 : 1;
	}
}

/**
 * @param {string} src
 * @param {number} i index of '['
 * @param {(i: number) => Loc} loc
 */
function readClass(src, i, loc) {
	const start = i;
	i++;
	let negated = false;
	if (src[i] === '^') {
		negated = true;
		i++;
	}
	/** @type {Array<[number, number]>} */
	const ranges = [];

	const readChar = () => {
		if (i >= src.length || src[i] === '\n') {
			throw new GrammarSyntaxError('unterminated character class', loc(start));
		}
		if (src[i] === '\\') {
			const { cp, end } = readEscape(src, i, '\\]-^[', loc);
			i = end;
			return cp;
		}
		const cp = /** @type {number} */ (src.codePointAt(i));
		i += cp > 0xffff ? 2 : 1;
		return cp;
	};

	while (true) {
		if (i >= src.length || src[i] === '\n') {
			throw new GrammarSyntaxError('unterminated character class', loc(start));
		}
		if (src[i] === ']') break;
		const lo = readChar();
		let hi = lo;
		if (src[i] === '-' && src[i + 1] !== ']' && src[i + 1] !== undefined) {
			i++;
			hi = readChar();
			if (hi < lo) {
				throw new GrammarSyntaxError('character class range out of order', loc(start));
			}
		}
		ranges.push([lo, hi]);
	}
	i++; // ]

	if (ranges.length === 0) {
		throw new GrammarSyntaxError('empty character class', loc(start));
	}
	ranges.sort((a, b) => a[0] - b[0]);
	return { negated, ranges, end: i };
}

/**
 * Render an expression back to notation (used in messages and `--try` output).
 * @param {Expr} e
 * @returns {string}
 */
export function show(e) {
	switch (e.type) {
		case 'choice':
			return e.alts.map(show).join(' / ');
		case 'seq':
			return e.items.map((x) => (x.type === 'choice' ? `(${show(x)})` : show(x))).join(' ');
		case 'opt':
		case 'star':
		case 'plus': {
			const inner = e.expr.type === 'choice' || e.expr.type === 'seq' ? `(${show(e.expr)})` : show(e.expr);
			return inner + (e.type === 'opt' ? '?' : e.type === 'star' ? '*' : '+');
		}
		case 'and':
		case 'not': {
			const inner = e.expr.type === 'choice' || e.expr.type === 'seq' ? `(${show(e.expr)})` : show(e.expr);
			return (e.type === 'and' ? '&' : '!') + inner;
		}
		case 'capture': {
			const inner = e.expr.type === 'choice' || e.expr.type === 'seq' ? `(${show(e.expr)})` : show(e.expr);
			return `$${e.name}:${inner}`;
		}
		case 'backref':
			return '$=' + e.name;
		case 'ref':
			return e.name;
		case 'ext':
			return '@' + e.name;
		case 'lit':
			return (e.ci ? 'i' : '') + JSON.stringify(e.value);
		case 'class':
			return e.source;
		case 'any':
			return '.';
	}
}
