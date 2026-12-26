// Implementations of the external nonterminals (see EXTERNALS.md).
//
// Each external is a function (ctx, index) -> end | -1 over UTF-16 indices of
// the (preprocessed) source text. The implementations follow the clauses of
// spec/00-front/07-external-nonterminals.md. Where the reference parser
// (packages/svelte/src/compiler/phases/1-parse) conforms to them, they mirror its
// reading strategies step by step, and they use the same acorn and
// @sveltejs/acorn-typescript module instances, so that the grammar can be
// differentially tested against the reference. Where the reference is defective
// (Annex F), the implementation follows the clause; the corpus files on which the
// two then differ are listed in reference-defects.json.

import { acorn, JSParser, TSParser as ReferenceTSParser, compiler } from './reference.js';

/**
 * @typedef {{
 *   source: string,      // preprocessed source text (see preprocess())
 *   ts: boolean,         // the [TS] parameter: component uses lang="ts"
 *   lfOnly: boolean,     // source contains no CR-only / U+2028 / U+2029 line breaks
 *   error: string | null // diagnostic of the last failed external, for messages
 * }} ExternalContext
 *
 * @typedef {{
 *   description: string,
 *   nullable: boolean,
 *   singleCodePoint?: boolean,
 *   match: (ctx: ExternalContext, index: number) => number
 * }} External
 */

// ---------------------------------------------------------------------------
// Source preprocessing and parse parameters
// ---------------------------------------------------------------------------

// Copied from packages/svelte/src/compiler/phases/1-parse/index.js
const regex_lang_attribute =
	/<!--[^]*?-->|<script\s+(?:[^>]*|(?:[^=>'"/]+=(?:"[^"]*"|'[^']*'|[^>\s]+)\s+)*)lang=(["'])?([^"' >]+)\1[^>]*>/g;

/**
 * The [TS] parse parameter: true iff the first match of regex_lang_attribute
 * that starts with `<s` (i.e. a script start tag, skipping matches that are
 * HTML comments) has lang value `ts`.
 * @param {string} text source text after BOM removal (not trimmed)
 */
export function detectTypeScript(text) {
	regex_lang_attribute.lastIndex = 0;
	let m;
	do m = regex_lang_attribute.exec(text);
	while (m && m[0][1] !== 's');
	regex_lang_attribute.lastIndex = 0;
	return m?.[2] === 'ts';
}

/**
 * Source text preprocessing performed by the reference before parsing:
 * strip one leading U+FEFF, then remove trailing white space (String.prototype.trimEnd).
 * @param {string} source
 */
export function preprocess(source) {
	const noBom = source.charCodeAt(0) === 0xfeff ? source.slice(1) : source;
	const text = noBom.trimEnd();
	return { text, ts: detectTypeScript(noBom), lfOnly: !/\r(?!\n)|[\u2028\u2029]/.test(text) };
}

// ---------------------------------------------------------------------------
// Helpers mirroring the reference parser
// ---------------------------------------------------------------------------

/** @param {number} cc */
export function isWhitespace(cc) {
	if (cc === 32 || (cc <= 13 && cc >= 9)) return true;
	if (cc < 160) return false;
	return (
		cc === 160 ||
		cc === 5760 ||
		(cc >= 8192 && cc <= 8202) ||
		cc === 8232 ||
		cc === 8233 ||
		cc === 8239 ||
		cc === 8287 ||
		cc === 12288 ||
		cc === 65279
	);
}

/** @param {string} s @param {number} i */
function skipWhitespace(s, i) {
	while (i < s.length && isWhitespace(s.charCodeAt(i))) i++;
	return i;
}

export const RESERVED_WORDS = new Set([
	'arguments', 'await', 'break', 'case', 'catch', 'class', 'const', 'continue', 'debugger',
	'default', 'delete', 'do', 'else', 'enum', 'eval', 'export', 'extends', 'false', 'finally',
	'for', 'function', 'if', 'implements', 'import', 'in', 'instanceof', 'interface', 'let', 'new',
	'null', 'package', 'private', 'protected', 'public', 'return', 'static', 'super', 'switch',
	'this', 'throw', 'true', 'try', 'typeof', 'var', 'void', 'while', 'with', 'yield'
]);

/**
 * The TypeScript parser with the early errors of ECMA-262 for assignment targets that
 * acorn-typescript does not report in parentheses and in an argument list (Annex F,
 * sec-annex-f-ts-parenthesized-target; scope.expr.strict, scope.assign.invalid-target): `eval` and
 * `arguments` in strict mode code, and a pattern as the target of an operator other than `=`.
 */
const TSParser = /** @type {typeof ReferenceTSParser} */ (
	class extends /** @type {any} */ (ReferenceTSParser) {
		/** @param {any} node @param {string} type */
		finishNode(node, type) {
			if (type === 'AssignmentExpression') {
				let target = node.left;
				while (target.type === 'ParenthesizedExpression') target = target.expression;
				const restricted = target.type === 'Identifier' && (target.name === 'eval' || target.name === 'arguments');
				const pattern = /^(Array|Object)(Pattern|Expression)$/.test(target.type) && node.operator !== '=';
				if (restricted || pattern) /** @type {any} */ (this).raise(target.start, 'Assigning to rvalue');
			}
			return super.finishNode(node, type);
		}
	}
);

class ParseFailure extends Error {
	/** @param {string} message @param {number} pos */
	constructor(message, pos) {
		super(message);
		this.pos = pos;
	}
}

/**
 * acorn.parseExpressionAt with the reference options. Returns the node and the
 * largest end offset of any comment acorn reported (comments between the
 * expression and the token following it are reported too).
 * @param {ExternalContext} ctx
 * @param {string} source
 * @param {number} index
 */
function parseExpressionAt(ctx, source, index) {
	let lastCommentEnd = -1;
	const Parser = ctx.ts ? TSParser : JSParser;
	try {
		const node = /** @type {any} */ (
			Parser.parseExpressionAt(source, index, {
				sourceType: 'module',
				ecmaVersion: 16,
				locations: true,
				preserveParens: true,
				onComment: (_block, _value, _start, end) => {
					if (end > lastCommentEnd) lastCommentEnd = end;
				}
			})
		);
		return { node, lastCommentEnd };
	} catch (/** @type {any} */ e) {
		throw new ParseFailure(e?.message ?? String(e), typeof e?.pos === 'number' ? e.pos : NaN);
	}
}

/**
 * Like the reference's remove_parens: replace every ParenthesizedExpression by its contents.
 * @param {any} node
 * @returns {any}
 */
function removeParens(node) {
	while (node && node.type === 'ParenthesizedExpression') node = node.expression;
	if (!node || typeof node !== 'object') return node;
	for (const key of Object.keys(node)) {
		if (key === 'loc') continue;
		const value = node[key];
		if (Array.isArray(value)) {
			for (let i = 0; i < value.length; i++) {
				if (value[i] && typeof value[i].type === 'string') value[i] = removeParens(value[i]);
			}
		} else if (value && typeof value === 'object' && typeof value.type === 'string') {
			node[key] = removeParens(value);
		}
	}
	return node;
}

/**
 * Read an identifier name like acorn's isIdentifierStart/isIdentifierChar (astral).
 * @param {string} s
 * @param {number} start
 * @returns {number} end, or -1 if no identifier starts at `start`
 */
function readWord(s, start) {
	if (start >= s.length) return -1;
	const code = /** @type {number} */ (s.codePointAt(start));
	if (!acorn.isIdentifierStart(code, true)) return -1;
	let end = start + (code <= 0xffff ? 1 : 2);
	while (end < s.length) {
		const c = /** @type {number} */ (s.codePointAt(end));
		if (!acorn.isIdentifierChar(c, true)) break;
		end += c <= 0xffff ? 1 : 2;
	}
	return end;
}

/**
 * The reference's read_expression (non-loose): returns the expression node
 * (parentheses removed) and the end index. Throws ParseFailure.
 * @param {ExternalContext} ctx
 * @param {string} template
 * @param {number} index
 * @returns {{ node: any, end: number }}
 */
function readExpression(ctx, template, index) {
	// read_simple_expression: identifier / member chain followed by `}`
	if (ctx.lfOnly) {
		const start = skipWhitespace(template, index);
		let end = readWord(template, start);
		if (end !== -1 && !RESERVED_WORDS.has(template.slice(start, end))) {
			/** @type {any} */
			let node = { type: 'Identifier', start, end, name: template.slice(start, end) };
			let ok = true;
			while (template[end] === '.') {
				const pend = readWord(template, end + 1);
				if (pend === -1) {
					ok = false;
					break;
				}
				node = {
					type: 'MemberExpression',
					start,
					end: pend,
					object: node,
					property: { type: 'Identifier', start: end + 1, end: pend },
					computed: false
				};
				end = pend;
			}
			if (ok && template[skipWhitespace(template, end)] === '}') {
				return { node, end };
			}
		}
	}

	const { node, lastCommentEnd } = parseExpressionAt(ctx, template, index);
	let end = node.end;
	if (lastCommentEnd > end) end = lastCommentEnd;
	return { node: removeParens(node), end };
}

const default_brackets = /** @type {Record<string, string>} */ ({ '{': '}', '(': ')', '[': ']' });

/**
 * The reference's match_bracket (utils/bracket.js). Returns the index after the
 * bracket that closes the one at `start`. Throws ParseFailure.
 * @param {string} template
 * @param {number} start
 * @param {Record<string, string>} [brackets]
 * @returns {number}
 */
function matchBracket(template, start, brackets = default_brackets) {
	const close = new Set(Object.values(brackets));
	/** @type {string[]} */
	const stack = [];
	let i = start;
	while (i < template.length) {
		const char = template[i++];
		if (char === "'" || char === '"' || char === '`') {
			i = matchQuote(template, i, char);
			continue;
		}
		if (char === '>' && close.has('>') && template[i - 2] === '=') continue;
		if (char in brackets) {
			stack.push(char);
		} else if (close.has(char)) {
			const popped = /** @type {string} */ (stack.pop());
			if (char !== brackets[popped]) throw new ParseFailure(`expected ${brackets[popped]}`, i - 1);
			if (stack.length === 0) return i;
		}
	}
	throw new ParseFailure('unexpected end of input', template.length);
}

/**
 * @param {string} template
 * @param {number} start
 * @param {string} quote
 */
function matchQuote(template, start, quote) {
	let escaped = false;
	let i = start;
	while (i < template.length) {
		const char = template[i++];
		if (escaped) {
			escaped = false;
			continue;
		}
		if (char === quote) return i;
		if (char === '\\') escaped = true;
		if (quote === '`' && char === '$' && template[i] === '{') i = matchBracket(template, i);
	}
	throw new ParseFailure('unterminated string constant', start);
}

/**
 * The reference's read_type_annotation (read/context.js). Returns the end index
 * (equal to `index` when there is no annotation).
 * @param {ExternalContext} ctx
 * @param {string} template
 * @param {number} index
 */
function readTypeAnnotation(ctx, template, index) {
	let i = skipWhitespace(template, index);
	if (!ctx.ts || template[i] !== ':') return index;
	i += 1;
	const insert = '_ as ';
	const a = i - insert.length;
	const t = template.slice(0, a) + insert + template.slice(i).replace(/\?(?=\s*:)/g, ' ');
	let expression = removeParens(parseExpressionAt(ctx, t, a).node);
	if (expression.type === 'AssignmentExpression') {
		let b = expression.right.start;
		while (t[b] !== '=') b -= 1;
		expression = removeParens(parseExpressionAt(ctx, t.slice(0, b), a).node);
	}
	if (expression.type === 'SequenceExpression') expression = expression.expressions[0];
	return expression.end;
}

/**
 * Run a method of the ECMAScript parser (the TypeScript parser when [TS]) on the tokens from
 * `index`. acorn reads the token after the construct too; the clauses that use this function look
 * only at the construct, so when the parser fails, the text before the failure is tried on its own:
 * that succeeds exactly when the construct is complete there and only the following token is
 * invalid.
 * @template {{ end: number }} T
 * @param {ExternalContext} ctx
 * @param {string} source
 * @param {number} index
 * @param {(p: any) => T} read
 * @returns {T}
 */
function parseAt(ctx, source, index, read) {
	const Parser = /** @type {any} */ (ctx.ts ? TSParser : JSParser);
	const attempt = (/** @type {string} */ text) => {
		const p = new Parser(
			{ sourceType: 'module', ecmaVersion: 16, locations: true, onComment: () => {} },
			text,
			index
		);
		p.nextToken();
		return read(p);
	};
	try {
		return attempt(source);
	} catch (/** @type {any} */ e) {
		const pos = typeof e?.pos === 'number' ? e.pos : NaN;
		if (pos > index && pos < source.length) {
			try {
				return attempt(source.slice(0, pos));
			} catch {}
		}
		throw new ParseFailure(e?.message ?? String(e), pos);
	}
}

/**
 * The identifiers that a binding pattern declares.
 * @param {any} node
 * @returns {any[]}
 */
function boundIdentifiers(node) {
	switch (node?.type) {
		case 'Identifier':
			return [node];
		case 'ObjectPattern':
			return node.properties.flatMap((/** @type {any} */ p) => boundIdentifiers(p.type === 'RestElement' ? p : p.value));
		case 'ArrayPattern':
			return node.elements.flatMap(boundIdentifiers);
		case 'RestElement':
			return boundIdentifiers(node.argument);
		case 'AssignmentPattern':
			return boundIdentifiers(node.left);
		default:
			return [];
	}
}

/**
 * acorn-typescript accepts `this` and optional names (`a?`) inside destructuring patterns, which
 * are not binding patterns, and `this` as a parameter, which an arrow function does not allow.
 * @param {any} p
 * @param {any[]} patterns
 */
function checkBindings(p, patterns) {
	for (const pattern of patterns) {
		const binding = pattern.type === 'AssignmentPattern' ? pattern.left : pattern;
		for (const id of boundIdentifiers(binding)) {
			if (id.name === 'this') p.raise(id.start, "Unexpected keyword 'this'");
			if (id.optional && id !== binding) p.raise(id.start, 'A binding element cannot be optional');
		}
	}
}

/**
 * ExternalPattern (sec-externalpattern). The reference (read_pattern, read/context.js) finds the
 * end of a destructuring pattern by bracket matching, without recognizing comments, and parses it
 * as an assignment target; that is a defect (sec-annex-f-pattern-comments). Throws ParseFailure.
 * @param {ExternalContext} ctx
 * @param {string} template
 * @param {number} start
 */
function readPattern(ctx, template, start) {
	const idEnd = readWord(template, start);
	if (idEnd !== -1) {
		const name = template.slice(start, idEnd);
		if (RESERVED_WORDS.has(name)) throw new ParseFailure(`'${name}' is a reserved word`, start);
		return readTypeAnnotation(ctx, template, idEnd);
	}
	const char = template[start];
	if (char !== '{' && char !== '[') throw new ParseFailure('expected identifier or destructure pattern', start);
	/** @type {number} */
	let i;
	try {
		i = parseAt(ctx, template, start, (p) => {
			const node = p.parseBindingAtom();
			p.checkLValPattern(node);
			checkBindings(p, [node]);
			return node;
		}).end;
	} catch (e) {
		matchBracket(template, start); // step 3.a: the failure of bracket matching goes first
		throw e;
	}
	return readTypeAnnotation(ctx, template, i);
}

/**
 * Find the outermost TSAsExpression whose end equals `end` (pre-order).
 * @param {any} node
 * @param {number} end
 * @returns {any}
 */
function findAssertion(node, end) {
	if (!node || typeof node !== 'object') return null;
	if (node.type === 'TSAsExpression' && node.end === end) return node;
	for (const key of Object.keys(node)) {
		if (key === 'loc') continue;
		const value = node[key];
		if (Array.isArray(value)) {
			for (const v of value) {
				if (v && typeof v.type === 'string') {
					const r = findAssertion(v, end);
					if (r) return r;
				}
			}
		} else if (value && typeof value === 'object' && typeof value.type === 'string') {
			const r = findAssertion(value, end);
			if (r) return r;
		}
	}
	return null;
}

/**
 * The expression part of the reference's `{#each ...}` reader (state/tag.js, open()).
 * Returns the index the reference parser is at just before it tests for `as`
 * (or, when there is no `as`, the end of the collection expression).
 * @param {ExternalContext} ctx
 * @param {string} source
 * @param {number} start
 */
function readEachExpression(ctx, source, start) {
	let template = source;
	/** @type {{ node: any, end: number } | null} */
	let result = null;
	while (!result) {
		try {
			result = readExpression(ctx, template, start);
		} catch (e) {
			if (!(e instanceof ParseFailure) || Number.isNaN(e.pos)) throw e;
			let end = e.pos - 2;
			while (end > start && template.slice(end, end + 2) !== 'as') end -= 1;
			if (end <= start) throw e;
			template = source.slice(0, end);
		}
	}

	let expression = result.node;
	const afterWs = skipWhitespace(source, result.end);

	if (source.startsWith('as', afterWs)) return afterWs;

	if (expression.type === 'SequenceExpression') expression = expression.expressions[0];
	const assertion = findAssertion(expression, expression.end);
	if (assertion) {
		let end = assertion.typeAnnotation.start - 2;
		while (source.slice(end, end + 2) !== 'as') end -= 1;
		return end;
	}
	return expression.end;
}

/**
 * ExternalSnippetParameters (sec-externalsnippetparameters). The reference (state/tag.js, open(),
 * `snippet`) finds the end of the list by counting parentheses, without recognizing literals and
 * comments; that is a defect (sec-annex-f-pattern-comments).
 * @param {ExternalContext} ctx
 * @param {string} template
 * @param {number} start index right after the snippet name and any white space
 */
function readSnippetParameters(ctx, template, start) {
	let index = start;
	/** @type {ParseFailure | null} */
	let failure = null;
	if (ctx.ts && template[index] === '<') {
		index = matchBracket(template, index, { '<': '>' });
		// the text between the brackets must be TypeScript type parameters
		try {
			const { end } = parseAt(ctx, template, start, (p) => p.tsParseTypeParameters(p.tsParseConstModifier));
			if (end !== index) failure = new ParseFailure('invalid type parameters', end);
		} catch (e) {
			if (!(e instanceof ParseFailure)) throw e;
			failure = e;
		}
	}
	index = skipWhitespace(template, index);
	if (template[index] !== '(') throw new ParseFailure("expected '('", index);
	if (!failure) {
		try {
			return parseAt(ctx, template, index, (p) => {
				const node = p.startNode();
				p.parseFunctionParams(node); // from `(` to `)`
				p.checkParams(node, false);
				checkBindings(p, node.params);
				return { end: p.lastTokEnd };
			}).end;
		} catch (e) {
			if (!(e instanceof ParseFailure)) throw e;
			failure = e;
		}
	}
	// steps 5 and 6: only the syntax error code depends on whether the parentheses are closed
	index += 1;
	let parentheses = 1;
	while (index < template.length && (template[index] !== ')' || parentheses !== 1)) {
		if (template[index] === '(') parentheses++;
		if (template[index] === ')') parentheses--;
		index += 1;
	}
	if (template[index] !== ')') throw new ParseFailure("expected ')'", index);
	throw failure;
}

/**
 * The reference's read_declaration (state/tag.js). Returns the end of the
 * VariableDeclaration, or throws ParseFailure when the text at `start` is not
 * a `let`/`const` declaration.
 * @param {ExternalContext} ctx
 * @param {string} template
 * @param {number} start
 */
function readLexicalDeclaration(ctx, template, start) {
	if (/^(?:var|interface|enum)\b/.test(template.slice(start, start + 12))) {
		throw new ParseFailure('declaration_tag_invalid_type', start);
	}
	const head = template.slice(start, start + 8);
	if (!/^(?:let|const)\b/.test(head) && !/^type\b/.test(head)) {
		throw new ParseFailure('not a let/const declaration', start);
	}
	const Parser = /** @type {any} */ (ctx.ts ? TSParser : JSParser);
	/** @type {any} */
	let statement;
	try {
		const p = new Parser({ sourceType: 'module', ecmaVersion: 16, locations: true, onComment: () => {} }, template, start);
		p.nextToken();
		statement = p.parseStatement(null, true, Object.create(null));
	} catch (/** @type {any} */ e) {
		throw new ParseFailure(e?.message ?? String(e), e?.pos ?? start);
	}
	if (statement.type !== 'VariableDeclaration') {
		throw new ParseFailure(`not a let/const declaration (${statement.type})`, start);
	}
	if (statement.kind !== 'let' && statement.kind !== 'const') {
		throw new ParseFailure('declaration_tag_invalid_type', start);
	}
	return statement.end;
}

/** @param {typeof acorn.Parser} Base */
function scriptParser(Base) {
	const C = /** @type {any} */ (Base);
	return class extends C {
		/** @param {any[]} args */
		parseStatement(...args) {
			const v = super.parseStatement(...args);
			this.undefinedExports = {};
			return v;
		}
	};
}
const ScriptJSParser = scriptParser(JSParser);
const ScriptTSParser = scriptParser(TSParser);

/**
 * The reference's read_script (read/script.js) content handling.
 * @param {ExternalContext} ctx
 * @param {string} template
 * @param {number} start
 */
function readProgram(ctx, template, start) {
	const m = /<\/script\s*>/.exec(template.slice(start));
	if (!m) throw new ParseFailure('unclosed <script>', template.length);
	const end = start + m.index;
	const source = template.slice(0, start).replace(/[^\n]/g, ' ') + template.slice(start, end);
	const Parser = /** @type {any} */ (ctx.ts ? ScriptTSParser : ScriptJSParser);
	try {
		Parser.parse(source, { sourceType: 'module', ecmaVersion: 16, locations: true, onComment: () => {} });
	} catch (/** @type {any} */ e) {
		throw new ParseFailure(e?.message ?? String(e), e?.pos ?? start);
	}
	return end;
}

/**
 * The reference's read_style (read/style.js) content handling: the content ends
 * at the first `</style` at which the CSS reader is between top-level rules.
 * Equivalently: the first occurrence of `</style` such that the text before it
 * is a complete style sheet.
 * @param {string} template
 * @param {number} start
 */
function readStyleSheet(template, start) {
	// The reader may look past the end tag (a comment that text after it closes), so the reference
	// reads the whole rest first; the search below is for a rest that is not a valid component.
	try {
		const css = compiler.parse(`<style>${template.slice(start)}`, { modern: true }).css;
		if (css) return start + css.content.end - '<style>'.length;
	} catch {}
	let from = start;
	/** @type {string} */
	let lastError = 'missing </style';
	while (true) {
		const occ = template.indexOf('</style', from);
		if (occ === -1) throw new ParseFailure(lastError, template.length);
		try {
			compiler.parseCss(template.slice(start, occ));
			return occ;
		} catch (/** @type {any} */ e) {
			lastError = `${e?.code ?? 'error'}: ${e?.message ?? e}`;
		}
		from = occ + 1;
	}
}

/**
 * Wrap a reader that throws ParseFailure into an External match function.
 * @param {(ctx: ExternalContext, template: string, index: number) => number} read
 * @returns {(ctx: ExternalContext, index: number) => number}
 */
function wrap(read) {
	return (ctx, index) => {
		try {
			return read(ctx, ctx.source, index);
		} catch (e) {
			if (e instanceof ParseFailure) {
				ctx.error = e.message;
				return -1;
			}
			throw e;
		}
	};
}

/**
 * @param {(cp: number) => boolean} test
 * @returns {(ctx: ExternalContext, index: number) => number}
 */
function codePoint(test) {
	return (ctx, index) => {
		const cp = ctx.source.codePointAt(index);
		if (cp === undefined || !test(cp)) return -1;
		return index + (cp > 0xffff ? 2 : 1);
	};
}

const LU = /^\p{Lu}$/u;

/** @type {Record<string, External>} */
export const externals = {
	Expression: {
		description: 'an ECMAScript Expression (TypeScript-extended when [TS])',
		nullable: false,
		match: wrap((ctx, t, i) => readExpression(ctx, t, i).end)
	},
	EachBlockExpression: {
		description: 'the collection expression of an each block',
		nullable: false,
		match: wrap(readEachExpression)
	},
	Pattern: {
		description: 'a binding pattern with an optional type annotation when [TS]',
		nullable: false,
		match: wrap(readPattern)
	},
	SnippetParameters: {
		description: 'snippet type parameters (when [TS]) and parenthesized parameter list',
		nullable: false,
		match: wrap(readSnippetParameters)
	},
	LexicalDeclaration: {
		description: 'a let or const declaration',
		nullable: false,
		match: wrap(readLexicalDeclaration)
	},
	Program: {
		description: 'script element contents that parse as an ECMAScript Module',
		nullable: true,
		match: wrap(readProgram)
	},
	StyleSheet: {
		description: 'style element contents that parse as a style sheet',
		nullable: true,
		match: wrap((_ctx, t, i) => readStyleSheet(t, i))
	},
	UnicodeIDStart: {
		description: 'a code point with the Unicode property ID_Start',
		nullable: false,
		singleCodePoint: true,
		match: codePoint((cp) => cp !== 36 && cp !== 95 && acorn.isIdentifierStart(cp, true))
	},
	UnicodeIDContinue: {
		description: 'a code point with the Unicode property ID_Continue',
		nullable: false,
		singleCodePoint: true,
		match: codePoint(
			(cp) => cp !== 36 && cp !== 0x200c && cp !== 0x200d && acorn.isIdentifierChar(cp, true)
		)
	},
	UnicodeUppercaseLetter: {
		description: 'a code point with the Unicode General_Category Lu',
		nullable: false,
		singleCodePoint: true,
		match: codePoint((cp) => LU.test(String.fromCodePoint(cp)))
	}
};
