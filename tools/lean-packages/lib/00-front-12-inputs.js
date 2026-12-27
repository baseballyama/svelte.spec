/**
 * The input of `svelte-model compile-verdict` (formal/lean/SvelteElements/Pkg00Front12Command.lean), for
 * tools/lean-packages/00-front-12.js: what the model takes as given for a source text. These are the answers of
 * the ECMAScript and TypeScript parsers and of the other external nonterminals (as 00-front-04.js), their
 * syntax trees (as 06-props-03.js), and the facts of tools/lean-check about names, tables and options.
 * No decision about a code is made here, and no code of the reference is read.
 */
import { parseExpressionAt } from 'acorn';
import { parse } from 'svelte/compiler';
import { externals, preprocess } from '../../../grammar/externals.js';
import { JSParser, TSParser } from '../../../grammar/reference.js';
import { astItem, namedReferences, runAst, BIN } from '../../lean-syntax/front.js';
import { convert } from '../../lean-check/convert.js';
import { codesInput, optValue } from '../../lean-check/codes.js';
import { cpMap, esConverter, extInput, moduleInput } from '../../lean-check/es.js';
import { a11yExtras } from '../../lean-check/a11y.js';
import { sideTable, moduleSideTable, declarations } from '../../lean-check/unified.js';
import { rekey, run } from '../../lean-check/unified-run.js';

// ---- the parsers and the external nonterminals ---------------------------------------------------

/**
 * The results of the parsers for one [TS], at every position of the source text where a signature or a
 * declaration can begin. The source texts are ASCII, so that UTF-16 indices are code
 * point offsets.
 * @param {string} text the preprocessed source text
 * @param {boolean} ts
 */
function parserTable(text, ts) {
  /** @param {number} i */
  const parser = (i) => {
    const P = /** @type {any} */ (ts ? TSParser : JSParser);
    const p = new P(
      { sourceType: "module", ecmaVersion: 16, locations: true },
      text,
      i,
    );
    p.nextToken();
    return p;
  };
  /** @type {Array<{ start: number, kind: string, pos: number | null }>} */
  const statements = [];
  /** @type {Array<[number, number]>} */
  const typeParameters = [];
  /** @type {Array<[number, number]>} */
  const parameters = [];
  const ctx = { source: text, ts, lfOnly: true, error: null };
  for (let i = 0; i < text.length; i++) {
    if (/^(?:let|const|type)\b/.test(text.slice(i))) {
      try {
        const s = parser(i).parseStatement(null, true, Object.create(null));
        if (s.type === "VariableDeclaration")
          statements.push({ start: i, kind: "declaration", pos: s.end });
        else
          statements.push({
            start: i,
            kind:
              s.type === "ExpressionStatement"
                ? "expressionStatement"
                : "other",
            pos: null,
          });
      } catch (/** @type {any} */ e) {
        if (typeof e.pos !== "number") throw e;
        statements.push({ start: i, kind: "fails", pos: e.pos });
      }
    } else if (ts && text[i] === "<") {
      try {
        const p = parser(i);
        typeParameters.push([
          i,
          p.tsParseTypeParameters(p.tsParseConstModifier).end,
        ]);
      } catch (/** @type {any} */ e) {
        if (typeof e.pos !== "number") throw e;
      }
    } else if (text[i] === "(") {
      // from `(`, the external nonterminal is the parameter list of the parser with its early errors
      const end = externals.SnippetParameters.match(ctx, i);
      if (end >= 0) parameters.push([i + 1, end]);
    }
  }
  return { statements, typeParameters, parameters, annotations: [] };
}

/**
 * The text that is parsed for one match of an external nonterminal, with the match at its own offset.
 * @type {Record<string, (text: string) => [string, string]>} the text before and after the match
 */
const AROUND = {
  expression: () => ["(", "\n)"],
  eachBlockExpression: () => ["(", "\n)"],
  pattern: () => ["(", "\n) => 0"],
  snippetParameters: () => ["", " => 0"],
  lexicalDeclaration: () => ["", ""],
  program: () => ["", ""],
};

/**
 * The source ranges of the nodes of the TypeScript extension in the text of one match with [TS] true
 * (sec-grammar-notation-ts-retry).
 * @param {string} text the preprocessed source text
 * @param {{ external: string, start: number, stop: number }} match
 */
function typescriptNodes(text, { external, start, stop }) {
  const [before, after] = AROUND[external](text);
  const P = /** @type {any} */ (TSParser);
  let program;
  try {
    program = P.parse(
      " ".repeat(Math.max(0, start - before.length)) + before + text.slice(start, stop) + after,
      { sourceType: "module", ecmaVersion: 16, locations: true },
    );
  } catch {
    return []; // the text has no such node of its own (an early error of the whole module, or `a as (b)`)
  }
  /** @type {Array<[number, number]>} */
  const nodes = [];
  (function walk(/** @type {any} */ n) {
    if (Array.isArray(n)) return n.forEach(walk);
    if (!n || typeof n !== "object") return;
    if (typeof n.type === "string") {
      if (
        n.type.startsWith("TS") ||
        n.importKind === "type" ||
        n.exportKind === "type"
      )
        nodes.push([n.start, n.end]);
    }
    for (const [k, v] of Object.entries(n)) if (k !== "loc") walk(v);
  })(program);
  return nodes;
}

/** The input of `syntax-note` for a source text. @param {string} source */
function noteItem(source) {
  if (/[^\0-\x7f]/.test(source))
    throw new Error("a source text must be ASCII");
  const { text, ts } = preprocess(source);
  const item = astItem(source);
  /** @param {any[]} table the answers without those that the model computes */
  const others = (table) =>
    table.filter(
      (e) =>
        e.external !== "snippetParameters" &&
        e.external !== "lexicalDeclaration",
    );
  return {
    item: {
      source,
      ts,
      externals: others(item.externals),
      ...(item.externalsTs && { externalsTs: others(item.externalsTs) }),
      parser: parserTable(text, ts),
      parserTs: parserTable(text, true),
    },
    typed: (item.externalsTs ?? [])
      .filter((/** @type {any} */ e) => e.stop !== null && AROUND[e.external])
      .map((/** @type {any} */ e) => ({
        ext: e.external,
        start: e.start,
        end: e.stop,
        nodes: typescriptNodes(text, e),
      })),
  };
}

// ---- the syntax trees ----------------------------------------------------------------------------

/** The nodes that the model erases itself (ts.erase.static) and `esConverter` would remove. */
const KEEP = new Set(['TSAsExpression', 'TSSatisfiesExpression', 'TSNonNullExpression', 'TSTypeAssertion', 'TSInstantiationExpression', 'ExportDefaultDeclaration']);

/** Whether a class element is erased with the types (ts.erase.declarations): a field with `declare`,
 *  an abstract member, an overload signature and an index signature. @param {any} m */
const erased = (m) => m.declare || m.abstract || m.type === 'TSIndexSignature' || m.value?.type === 'TSDeclareMethod';

/** A computed key without its TypeScript wrappers (ts.erase.expressions): the model gets the name of a
 *  key next to its expression. @param {any} k @returns {any} */
const bare = (k) => (/^TS.*(Expression|Assertion)$/.test(k.type) ? bare(k.expression) : k);

/** A copy of an ESTree node in which the nodes to keep have another type, so that `esConverter`
 *  writes them as `node`s. The class elements that TypeScript erases, and the wrappers around computed
 *  keys, are left out: the erasure of the model (`Prog.erase`) removes only the wrappers around
 *  expressions. @param {any} n @returns {any} */
function mark(n) {
	if (Array.isArray(n)) return n.map(mark);
	if (!n || typeof n !== 'object' || n instanceof RegExp) return n;
	// `parse` keeps the parentheses in the parameters of a snippet block only
	if (n.type === 'ParenthesizedExpression') return mark(n.expression);
	if (n.type === 'ClassBody') n = { ...n, body: n.body.filter((/** @type {any} */ m) => !erased(m)) };
	if (n.computed && n.key) n = { ...n, key: bare(n.key) };
	if (n.computed && n.property) n = { ...n, property: bare(n.property) };
	/** @type {any} */
	const o = {};
	for (const k of Object.keys(n)) o[k] = k === 'metadata' || k === 'loc' ? undefined : mark(n[k]);
	if (KEEP.has(o.type)) return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner: o.expression ?? o.declaration };
	if (o.type === 'ExportNamedDeclaration' && o.declaration) return { type: `Keep:${o.type}`, start: o.start, end: o.end, inner: o.declaration };
	return o;
}

/** Removes the prefix of `mark`. @param {any} t @returns {any} */
const unmark = (t) => JSON.parse(JSON.stringify(t).replaceAll('"type":"Keep:', '"type":"'));

const TEMPLATE = /^(Root|Fragment|Text|Comment|.*Tag|.*Block|Attribute|SpreadAttribute|.*Directive|RegularElement|Component|Svelte[A-Z].*|SlotElement|TitleElement)$/;

/** The value of a `let:` directive as a binding pattern (Annex B): `parse` gives an object or array
 *  literal. @param {any} n @returns {any} */
function patternOf(n) {
	if (n?.type === 'ObjectExpression') return { ...n, type: 'ObjectPattern', properties: n.properties.map(patternOf) };
	if (n?.type === 'ArrayExpression') return { ...n, type: 'ArrayPattern', elements: n.elements.map(patternOf) };
	if (n?.type === 'Property') return { ...n, value: patternOf(n.value) };
	if (n?.type === 'AssignmentExpression') return { ...n, type: 'AssignmentPattern', left: patternOf(n.left) };
	if (n?.type === 'SpreadElement') return { ...n, type: 'RestElement', argument: patternOf(n.argument) };
	return n;
}

/** The syntax trees of the statements of the scripts and of the JavaScript fragments of the template,
 *  and the keys of the properties of the object patterns that are not computed. @param {string} source */
export function syntaxOf(source) {
	const ast = /** @type {any} */ (parse(source, { modern: true }));
	const cp = cpMap(source);
	const { conv } = esConverter(cp);
	/** @type {any[]} */
	const trees = [];
	/** @type {any[]} */
	const keys = [];
	const patterns = (/** @type {any} */ n) => {
		if (Array.isArray(n)) return void n.forEach(patterns);
		if (!n || typeof n !== 'object') return;
		if (n.type === 'ObjectPattern')
			for (const q of n.properties) {
				if (q.type !== 'Property' || q.computed) continue;
				const k = q.key;
				const key = k.type === 'Identifier' ? { name: { n: k.name } } : typeof k.value === 'string' ? { string: { value: k.value } } : { number: { text: String(k.value) } };
				keys.push({ sp: { start: cp[q.start], stop: cp[q.end] }, key });
			}
		for (const k of Object.keys(n)) if (k !== 'metadata' && k !== 'loc') patterns(n[k]);
	};
	const js = (/** @type {any} */ n) => {
		patterns(n);
		trees.push(unmark(conv(mark(n))));
	};
	for (const s of [ast.module, ast.instance]) if (s) s.content.body.forEach(js);
	const visit = (/** @type {any} */ n) => {
		if (Array.isArray(n)) return void n.forEach(visit);
		if (!n || typeof n !== 'object' || typeof n.type !== 'string') return;
		if (n.type === 'BlockStatement' || !TEMPLATE.test(n.type)) return void js(n);
		if (n.type === 'ConstTag') {
			js(n.declaration.declarations[0].id);
			js(n.declaration.declarations[0].init);
			return;
		}
		if (n.type === 'DeclarationTag') return void js(n.declaration);
		if (n.type === 'LetDirective') return void (n.expression && js(patternOf(n.expression)));
		for (const k of Object.keys(n)) {
			if (['metadata', 'module', 'instance', 'css', 'options', 'comments', 'loc'].includes(k)) continue;
			// the name of a snippet block is in the abstract syntax
			if (n.type === 'SnippetBlock' && k === 'expression') continue;
			visit(n[k]);
		}
	};
	visit(ast.fragment);
	if (ast.options) visit(ast.options.attributes);
	return { trees, keys };
}

/** A copy of an abstract syntax in which the JavaScript fragments have the text `text`, which has the
 *  offsets of the source text. @param {any} n @param {string} text @returns {any} */
function withText(n, text) {
	if (Array.isArray(n)) return n.map((x) => withText(x, text));
	if (!n || typeof n !== 'object') return n;
	const o = Object.fromEntries(Object.entries(n).map(([k, v]) => [k, withText(v, text)]));
	if (typeof o.text === 'string' && o.span && o.span.stop - o.span.start === o.text.length) o.text = text.slice(o.span.start, o.span.stop);
	return o;
}

/**
 * The source text without the TypeScript wrappers around the expressions of the render and debug tags
 * (ts.erase.expressions), with spaces in their place. The parser of the reference rejects such a tag
 * (Annex F, sec-annex-f-tag-typescript-wrapper), so that it gives no syntax tree for the text itself.
 * @param {string} source
 */
function unwrapped(source) {
	if (!preprocess(source).ts) return source;
	const chars = source.split('');
	for (const m of source.matchAll(/\{@(?:render|debug)\s+/g)) {
		const a = m.index + m[0].length;
		let n;
		try {
			n = /** @type {any} */ (TSParser).parseExpressionAt(source, a, { sourceType: 'module', ecmaVersion: 16, locations: true });
		} catch {
			continue;
		}
		for (const e of n.type === 'SequenceExpression' ? n.expressions : [n]) {
			const b = bare(e);
			for (let i = e.start; i < e.end; i++) if ((i < b.start || i >= b.end) && !/\s/.test(chars[i])) chars[i] = ' ';
		}
	}
	return chars.join('');
}

/**
 * The positions of the expressions whose parse fails at a `>` that directly follows a `/`, or in a regular
 * expression literal that begins with `/>` and is not well-formed (markup.error.expression-runs-on).
 * @param {string} source
 * @returns {number[]}
 */
function selfClosing(source) {
	const out = [];
	for (const m of source.matchAll(/\{\s*/g)) {
		const a = m.index + m[0].length;
		try {
			parseExpressionAt(source, a, { ecmaVersion: 'latest', sourceType: 'module', allowAwaitOutsideFunction: true });
		} catch (/** @type {any} */ e) {
			const literal = /regular expression/i.test(e.message) && source.startsWith('/>', e.pos);
			if (literal || (e.pos > a && source.startsWith('/>', e.pos - 1))) out.push(a);
		}
	}
	return out;
}

// ---- the items -----------------------------------------------------------------------------------

/**
 * The `facts` of a component with the abstract syntax `component` of the Lean front end.
 * @param {string} source
 * @param {any} co the compile options
 * @param {string} filename
 * @param {any} conv the result of `convert`, or null
 * @param {any} component
 */
function factsOf(source, co, filename, conv, component) {
	const base = conv ?? { syntax: { externals: [], fragments: [] }, static: { bound: [], sites: [] }, options: { runes: null, customElement: false, experimentalAsync: false } };
	/** @type {any} */
	const input = codesInput({ ...base, component, ...rekey(withText(component, unwrapped(source)), base.syntax, base.static) }, source, co, { filename, warnings: [] });
	const { renderer } = a11yExtras(input.component, co, [], filename);
	// where the parser of the reference does not accept the source text, there are no trees: the early errors that
	// it reports itself are about the abstract syntax only
	const js = conv ? { es: extInput(input, unwrapped(source)).es, ...syntaxOf(unwrapped(source)) } : { es: [], trees: [], keys: [] };
	return { ...input, renderer, side: sideTable(source), ...js };
}

/**
 * The outcome of the model for each source text: `{ accepted, code?, codes }`, or `{ error }`.
 * @param {Array<{ source: string, options?: any, module?: boolean }>} cases
 * @param {string} [filename]
 * @returns {Promise<any[]>}
 */
export async function verdicts(cases, filename = '/main.svelte') {
	/** @type {any[]} */
	const items = [];
	const components = cases.filter((c) => !c.module);
	const convs = components.map((c) => {
		try {
			return convert(unwrapped(c.source), c.options ?? {});
		} catch {
			return null; // the parser of the reference does not accept the source text
		}
	});
	const front = components.map((c, i) => {
		const it = astItem(c.source, { fragments: convs[i]?.syntax.fragments ?? [] });
		return { ...it, declarations: declarations(c.source, it) };
	});
	const asts = front.length ? await runAst(front, { command: { cmd: BIN, args: ['ast-int'], cwd: process.cwd() } }) : [];
	let k = 0;
	for (const c of cases) {
		const co = c.options ?? {};
		if (c.module) {
			let module = null;
			try {
				module = await moduleInput(c.source);
			} catch {} // the ECMAScript parser does not match the source text
			items.push({
				module: module && {
					...module,
					trees: syntaxOf(`<script module>${c.source}</script>`).trees,
					side: await moduleSideTable(c.source),
					compileOptions: optValue({ generate: 'client', dev: false, ...co, filename }, filename)
				}
			});
			continue;
		}
		const ast = asts[k];
		const facts = ast.ok ? factsOf(c.source, co, filename, convs[k], ast.component) : null;
		items.push({ note: noteItem(c.source), selfClosing: selfClosing(c.source), facts });
		k++;
	}
	const refs = await namedReferences();
	return run('compile-verdict', { namedReferences: refs.one, namedReferencesTwo: refs.two, items });
}
