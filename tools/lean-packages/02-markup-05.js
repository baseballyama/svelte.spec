#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-02-markup-05) for `svelte-ignore` comments
 * (sec-svelte-ignore) and the warnings about bidirectional control characters (sec-text-warnings), the
 * work package 02-markup-05, from the Lean model of the static semantics
 * (formal/lean/SvelteStatic/Pkg02Markup05*.lean, Annex D): `svelte-model check-ignores` runs
 * `checkIgnores`, the function that the theorems of the package are about.
 *
 * The input is that of `check-unified` (tools/lean-check/unified-run.js), and `js`: the comments, the
 * spans of the nodes and the literals of all the JavaScript of the component, as an ECMAScript parser
 * gives them (`jsFacts`). Which comment applies to which node, which literals are reported, and what a
 * comment suppresses are decided in Lean. The other answers of the oracle about comments and string
 * literals are not used.
 *
 * A test compares the multiset of all the warnings of a component. A case has `works` when the comments
 * suppress the warnings, and `fails` when they do not: then the count of the code shows how many do not.
 *
 * For the cases in which comments suppress warnings, the script requires that the model reports these
 * warnings when the comments are no `svelte-ignore` comments, so that no such test is empty.
 *
 * The script also compares, for the cases and for TABLE (the text of a comment, the nodes between a
 * comment and an element, what stands between a statement and a JavaScript comment, and the nodes before
 * a `script` element, in both modes, the positions of comments and string literals in the JavaScript, and
 * every code of the catalogue of Annex C as a word), the warnings of the model with those of `compile` of the
 * reference, and stops if they differ. It stops too if a component has an error, or if the spans of its
 * template are not nested (`SpansNested`, a hypothesis of the theorems).
 *
 * Not generated, because the reference has a known defect: the word
 * `module-script-reactive-declaration` (sec-annex-f-ignore-legacy-name; 02-markup and
 * 90-formal-static-codes test it), in runes mode a word that is no warning code in the comment before a `script` element (sec-annex-f-ignore-script), a
 * comment in a module script before an instance script (sec-annex-f-ignore-module-script), a comment
 * among the children of a component (sec-annex-f-ignore-component-children), `store_rune_conflict`, and
 * an unknown word in a comment after one that ignores `bidirectional_control_characters`, both before a
 * text with such a character: the reference does not evaluate the second comment for this text. Not
 * generated either are string literals and comments in the nodes that the analysis of the reference does
 * not visit: import declarations, the context of an each block, the patterns of an await block; and a
 * comment directly before the call of a render tag or before the first function of a `bind:` pair. The
 * reference reports nothing there and ignores no code. The reference keeps the state of a regular expression between string values
 * (sec-annex-f-bidi): every literal of the cases that has a bidirectional control character comes after a
 * literal without one, which resets that state.
 *
 *   node tools/lean-packages/02-markup-05.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { compile, parse } from 'svelte/compiler';
import { convert } from '../lean-check/convert.js';
import { codesInput } from '../lean-check/codes.js';
import { cpMap, extInput } from '../lean-check/es.js';
import { a11yExtras } from '../lean-check/a11y.js';
import { sideTable, declarations } from '../lean-check/unified.js';
import { rekey, run } from '../lean-check/unified-run.js';
import { jsFacts } from '../lean-check/js-facts.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-02-markup-05';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

const SYNTAX = 'markup.ignore.syntax';
const RUNES_LIST = 'markup.ignore.runes-list';
const LEGACY_LIST = 'markup.ignore.legacy-list';
const UNKNOWN = 'markup.ignore.unknown-code';
const LEGACY_CODE = 'markup.ignore.legacy-code';
const LEGACY_TABLE = 'markup.ignore.legacy-table';
const SUPPRESS = 'markup.ignore.suppress';
const BETWEEN = 'markup.ignore.text-between';
const SIBLINGS = 'markup.ignore.not-siblings';
const SCRIPT = 'markup.ignore.script';
const TRAILING = 'markup.ignore.script-trailing';
const ELEMENT = 'markup.ignore.script-element';
const PARSE = 'markup.ignore.parse-warnings';
const NO_NODE = 'markup.ignore.no-node';
const BIDI = 'text.warning.bidi';
const BIDI_JS = 'text.warning.bidi-js';
const BIDI_IGNORE = 'text.warning.bidi-ignore';

/** @typedef {{ name: string, spec: string[], runes: boolean, what: string, source: string }} Case */
/** @type {Case[]} */
const CASES = [];
/** @param {string} name @param {string[]} spec @param {boolean} runes @param {string} what @param {string} source */
const add = (name, spec, runes, what, source) => CASES.push({ name, spec, runes, what, source: `${source}\n` });

const IMG = 'a11y_missing_attribute';
/** @param {string} data */
const ignore = (data) => `<!-- svelte-ignore ${data} -->`;
/** `state_referenced_locally` for the initializer of `v`, with a comment before the statement. */
const read = (/** @type {string} */ v, /** @type {string} */ comment = '') => `${comment}let ${v} = s;`;
const S = 'state_referenced_locally';
/** @param {string} body @param {string} [rest] @param {string} [attributes] */
const script = (body, rest = '', attributes = '') => `<script${attributes}>\n\t${body.replace(/\n/g, '\n\t')}\n</script>${rest && '\n\n'}${rest}`;

// ---- the form of a comment -------------------------------------------------------------------------
const FORMS = ['svelte-ignore X', ' svelte-ignore\tX ', '\n\t svelte-ignore\n\tX\n', '\u00a0svelte-ignore\u00a0X', '\ufeffsvelte-ignore\u2003X', 'svelte-ignore  \r X'];
const NO_FORMS = [' svelte-ignore: X', ' svelte-ignore, X', 'svelte-ignore\u200bX', 'svelte-ignoreX', 'svelte-ignore', ' svelte-ignore-next X', ' Svelte-ignore X', ' x svelte-ignore X', ' svelte ignore X', ' svelte_ignore X', '\u200bsvelte-ignore X', '* svelte-ignore X'];
const form = (/** @type {string[]} */ list) => list.map((d) => `<!--${d.replace('X', IMG)}--><img>`).join('\n');
const formJs = (/** @type {string[]} */ list) => script(['let s = $state(0);', ...list.map((d, i) => `/*${d.replace('X', S)}*/\nlet v${i} = s;`)].join('\n'));
add('syntax-html-works', [SYNTAX], true, 'White space of several kinds before and after `svelte-ignore` in HTML comments', form(FORMS));
add('syntax-html-fails', [SYNTAX], true, 'HTML comments with another code point after `svelte-ignore`, other text before it, or another spelling', form(NO_FORMS));
add('syntax-js-works', [SYNTAX, SCRIPT], true, 'White space of several kinds before and after `svelte-ignore` in JavaScript comments', formJs(FORMS).replace('</script>', `\t// svelte-ignore ${S}\n\tlet w = s;\n</script>`));
add('syntax-js-fails', [SYNTAX, SCRIPT], true, 'JavaScript comments with another code point after `svelte-ignore`, other text before it, or another spelling', formJs(NO_FORMS));

// ---- the code list --------------------------------------------------------------------------------
add('runes-list-works', [RUNES_LIST], true, 'In runes mode a code after codes with a comma directly after them, whatever stands after the comma, and prose after the last code', [`a11y_hidden, ${IMG}`, `a11y_hidden,${IMG} (${IMG}) foo, bar`, `a11y_hidden,\n\t\ta11y_autofocus,, . ${IMG}: because`, `=> (${IMG}, a11y_hidden. foo_bar`].map((d) => `${ignore(d)}<img>`).join('\n'));
add('runes-list-fails', [RUNES_LIST], true, 'In runes mode a code after a code without a comma directly after it, and code points that are part of a word', [`a11y_hidden ${IMG}`, `a11y_hidden , ${IMG}`, `a11y_hidden; ${IMG}`, `a11y_hidden\u00a0,${IMG}`].map((d) => `${ignore(d)}<img>`).join('\n'));
add('legacy-list-works', [LEGACY_LIST], false, 'In legacy mode every word is a code, whatever separates the words, and `-` in a word stands for `_`', [`a11y_hidden ${IMG}`, `because of foo; (${IMG})`, 'a11y-missing-attribute', 'a11y-missing_attribute', `é${IMG}.`, `foo\u00a0,\n${IMG}`].map((d) => `${ignore(d)}<img>`).join('\n'));
add('legacy-list-fails', [LEGACY_LIST], false, 'In legacy mode words that only contain the code or differ in case, and no warnings about unknown words', [`${IMG}s foo_bar`, `x${IMG}`, `$${IMG}`, `${IMG}-`, 'A11y-missing-attribute', 'a11y missing attribute', 'a11y--missing-attribute'].map((d) => `${ignore(d)}<img>`).join('\n'));

// ---- unknown and legacy words ----------------------------------------------------------------------
const TABLE_WORDS = ['non-top-level-reactive-declaration', 'empty-block', 'avoid-is', 'invalid-html-attribute', 'a11y-structure', 'illegal-attribute-character', 'invalid-rest-eachblock-binding', 'unused-export-let'];
add('unknown-code', [UNKNOWN, RUNES_LIST], true, 'In runes mode one warning for each listed word that is no code: twice for the same word, not for the words after the list or for known and runtime codes', `${ignore('foo, a11y_hidden, foo, $x-1, await_waterfall, A11Y_HIDDEN bar, baz')}<p></p>\n${ignore('non-top-level-reactive_declaration')}<p></p>\n${script('// svelte-ignore qux, hydration_html_changed, empty_block\nlet a = 1;')}\n{a}`);
add('legacy-code', [LEGACY_CODE, LEGACY_TABLE, UNKNOWN], true, 'In runes mode the words of the table of legacy codes and codes with `-` are reported and suppress nothing', `${ignore(`${TABLE_WORDS.join(', ')}, a11y-hidden, avoid_is`)}<p is="a-b" a:b="c" className="d"></p>\n${ignore('a11y-missing-attribute')}<img>\n${ignore(`a11y-missing-attribute, ${IMG}`)}<img>\n${script('// svelte-ignore state-snapshot-uncloneable\nlet a = 1;')}\n{a}`);
add('legacy-table', [LEGACY_TABLE, LEGACY_LIST], false, 'In legacy mode the words of the table suppress the code of their row', `${script('let list = [[1]], y;\n// svelte-ignore unused-export-let\nexport let x = 1;\nfunction f() {\n\t// svelte-ignore non-top-level-reactive-declaration\n\t$: y = 1;\n}\nf;')}\n${ignore('avoid-is')}<p is="a-b"></p>\n${ignore('empty-block')}{#if y} {/if}\n${ignore('invalid-html-attribute')}<p className="d"></p>\n${ignore('illegal-attribute-character')}<p a:b="c"></p>\n${ignore('a11y-structure')}<div><figcaption>a</figcaption></div>\n${ignore('invalid-rest-eachblock-binding')}{#each list as [...rest]}<input bind:value={rest[0]}>{/each}`);

// ---- the nodes that a comment applies to -----------------------------------------------------------
add('suppress-inside', [SUPPRESS], true, 'A comment before an element suppresses the warnings of its attributes, expressions and content at any depth, in blocks and snippets, and not those of other codes', `${script('import Child from \'./Child.svelte\';\nlet s = $state(0);\nconst f = (x) => x;')}\n\n${ignore(`${IMG}, attribute_quoted, perf_avoid_nested_class`)}\n<section is="a-b"><Child a="{s}"><img></Child>{#if s}<img>{:else}{#each [1] as i}{i}<img>{:else}<b><img></b>{/each}{/if}\n{#await s}<img>{:then}<img>{:catch}<img>{/await}{#key s}<img>{/key}{#snippet g()}<img>{/snippet}{@render g()}\n<svelte:boundary><img>{#snippet failed()}<img>{/snippet}</svelte:boundary><button hidden="a" onclick={() => { class A {} return f(A); }}>x</button></section>`);
add('suppress-nodes', [SUPPRESS], true, 'Comments before blocks, tags and components, with codes of two enclosing nodes together', `${script("import Child from './Child.svelte';\nlet s = 1;")}\n\n${ignore(IMG)}\n{#if s}\n\t<img>\n\t${ignore('attribute_quoted')}\n\t{#key s}<Child a="{s}"><img></Child>{/key}\n\t<Child b="{s}" />\n{/if}\n${ignore('block_empty')}{#each [1] as i} {/each}{#each [2] as j} {/each}\n${ignore('attribute_quoted')}<Child c="{s}" />\n${ignore('slot_element_deprecated')}<slot />`);
const NODES = ['<b></b>', '{s}', '{@html s}', '{#if s}x{/if}', '{#each [1] as i}{i}{/each}', '{#key s}x{/key}', '{#await s}x{/await}', '{@render g()}', '{@debug s}', '<svelte:element this={s} />', '<Child />'];
add('between-works', [BETWEEN], true, 'White space, other text, character references and other comments between a comment and the element', `${ignore(IMG)}<img>\n${ignore(IMG)}\n\n<img>\n${ignore(IMG)}\nsome text &amp; more\n<!-- c --><!---->text<img>\n${ignore(IMG)}<!-- svelte-ignore a11y_hidden -->\n<img>\n${ignore('a11y_hidden')}\n${ignore(IMG)}<img>`);
add('between-fails', [BETWEEN, SIBLINGS], true, 'Each other kind of node between a comment and the element', `${script("import Child from './Child.svelte';\nlet s = 'p';")}\n\n${NODES.map((n) => `<div>${ignore(IMG)}${n}<img></div>`).join('\n')}\n<div>${ignore(IMG)}{#snippet g()}x{/snippet}<img></div>`);
add('siblings', [SIBLINGS, SUPPRESS], false, 'In legacy mode a comment has no effect on the elements after the first one, inside or outside its fragment, or before the comment', `<img><div>${ignore(IMG)}<img><img>text<img></div><img>\n<div><!-- c -->${ignore(IMG)}</div><img>\n{#if true}${ignore(IMG)}<img>{:else}<img>{/if}<img>\n${ignore(IMG)}`);

// ---- JavaScript comments ---------------------------------------------------------------------------
add('script-works', [SCRIPT], true, 'Line and block comments before a statement, a declaration in a function, a class member, an argument, an array element, a property value and a declarator, one or several comments', script(`let s = $state(0);\n// svelte-ignore ${S}\nlet a = s;\n/* svelte-ignore ${S} */ let b = [s, () => s, s];\n/* svelte-ignore ${S} */\n// c\n/* d */\n\nlet c = { x: { y: s } };\nlet d = Math.max(/* svelte-ignore ${S} */ s, 1);\nlet e = [\n\t/* svelte-ignore ${S} */ s\n];\nlet f = { x: /* svelte-ignore ${S} */ s };\nlet g = /* svelte-ignore ${S} */ s;\nlet\n\t/* svelte-ignore ${S} */\n\th = s;\nfunction k() {\n\t// svelte-ignore perf_avoid_inline_class\n\treturn new (class {})();\n}\nif (a) {\n\t// svelte-ignore ${S}\n\tlet z = s;\n\tz;\n}\nk;`, '{a}{b}{c}{d}{e}{f}{g}{h}'));
add('script-fails', [SCRIPT], true, 'A comment has no effect on the statements before or after the one it precedes, on the rest of the declaration, or on other codes', script(`let s = $state(0);\nlet a = s;\n// svelte-ignore ${S}\nlet b = 1;\nlet c = s;\nlet d = /* svelte-ignore ${S} */ s + s;\n/* svelte-ignore perf_avoid_inline_class */\nlet e = s;`, '{a}{b}{c}{d}{e}'));
add('script-markup', [SCRIPT, SUPPRESS], true, 'JavaScript comments in expressions of the markup, before the expression, before a statement in it and at the end of it', `<button onclick={() => {\n\tconst a = () => {\n\t\t// svelte-ignore perf_avoid_nested_class\n\t\tclass A {}\n\t\treturn A;\n\t};\n\tclass B {}\n\treturn [a, B];\n}}>x</button>\n<button onclick={/* svelte-ignore perf_avoid_nested_class */ () => { class C {} return C; }}>x</button>\n<button onclick={() => { class D {} return D; /* svelte-ignore perf_avoid_nested_class */ }}>x</button>\n{/* svelte-ignore bidirectional_control_characters */ 'a\u202a'}`);
add('trailing', [TRAILING, SCRIPT], true, 'A comment after a node with only `,`, `)`, spaces and tabs between them does not apply to the next node', script(`let s = $state(0);\nlet a = 1; /* svelte-ignore ${S} */ let b = s;\nlet c = 1, /* svelte-ignore ${S} */ d = s;\nlet e = Math.max(1, /* svelte-ignore ${S} */ s);\nlet f = 1;\t \t// svelte-ignore ${S}\nlet g = s;\nlet h = [1 ,\t/* svelte-ignore ${S} */ s];\nMath.max(1) /* svelte-ignore ${S} */\nlet i = s;`, '{a}{b}{c}{d}{e}{f}{g}{h}{i}'));
add('trailing-not', [TRAILING, SCRIPT], true, 'A line terminator, another comment or an operator between the node and the comment: the comment applies to the next node', script(`let s = $state(0);\nlet a = 1;\n/* svelte-ignore ${S} */ let b = s;\nlet c = 1,\n\t/* svelte-ignore ${S} */ d = s;\nlet e = Math.max(1,\n\t/* svelte-ignore ${S} */ s);\nlet f = 1; /* c */ /* svelte-ignore ${S} */ let g = s;\nlet h = 1 + /* svelte-ignore ${S} */ s;`, '{a}{b}{c}{d}{e}{f}{g}{h}'));

add('script-parentheses', [SCRIPT, UNKNOWN], true, 'A comment before a parenthesized expression applies to it, also with a comment inside the parentheses; the parentheses of arguments are not part of the argument', `${script(`let s = $state(0);\nlet a = /* svelte-ignore ${S} */ (s);\nlet b = /* svelte-ignore ${S} */ ((/* c */ s)) + s;\nlet c = Math.max(/* svelte-ignore ${S} */ (s, s), s);\nlet d = [/* svelte-ignore ${S}, foo */ (s)];`)}\n{a}{b}{c}{d}{/* svelte-ignore bar */ (a)}{#if /* svelte-ignore baz */ ((a))}x{/if}`);

// ---- the comment before a script element -----------------------------------------------------------
const BODY = `let s = $state(0);\nlet a = s;\nclass A {\n\tb = [s];\n}\nA;`;
const MODULE = 'function f() {\n\treturn new (class {})();\n}\nf;';
add('script-element-works', [ELEMENT], true, 'The comment directly before a module and an instance `script` element, with white space between them, suppresses the listed warnings of the whole content', `<!-- c -->${ignore('perf_avoid_inline_class')}${script(MODULE, '', ' module')}\n<p>x</p>\n<!-- c -->\n${ignore(S)}\n\n${script(BODY, '{a}')}`);
add('script-element-fails-text', [ELEMENT], true, 'Text between the comment and the `script` element', `${ignore(S)}\nx\n${script(BODY, '{a}')}`);
add('script-element-fails-comment', [ELEMENT], true, 'Another comment between the comment and the `script` element', `${ignore(S)}\n<!-- c -->\n${script(BODY, '{a}')}`);
add('script-element-fails-node', [ELEMENT], true, 'An element between the comment and the `script` element, and a comment after it', `${ignore(S)}\n<p>x</p>\n${script(BODY)}\n${ignore(S)}\n{a}`);
add('script-element-other', [ELEMENT, SUPPRESS], true, 'The comment before a `script` element has no effect on the other `script` element, and applies to the next node of the template', `${script(MODULE, '', ' module')}\n${ignore(`${S}, perf_avoid_inline_class, ${IMG}`)}\n${script(BODY)}\n<img><img>\n{a}`);

// ---- the warnings of the parser --------------------------------------------------------------------
add('parse-warnings', [PARSE], true, 'Comments that list the warnings of the parser do not suppress them', `${ignore('script_unknown_attribute')}\n${script('let a = 1;', '', ' foo')}\n${ignore('element_implicitly_closed')}\n<div><p>a<div></div></div>\n${ignore('svelte_element_invalid_this')}\n<svelte:element this="div">{a}</svelte:element>`);

// ---- comments that are not evaluated ---------------------------------------------------------------
add('no-node', [NO_NODE], true, 'No warnings about the words of comments that apply to nothing: at the end of a fragment, followed only by comments and text, and in JavaScript before the end of a block or of the program', `${script('let a = 1;\nfunction f() {\n\ta;\n\t// svelte-ignore foo, empty-block\n}\nf;\n// svelte-ignore foo, empty-block')}\n\n<div>{a}${ignore('foo, empty-block')}</div>\n<div>${ignore('foo, empty-block')} text <!-- c --></div>\n{#if a}x${ignore('foo, empty-block')}{:else}${ignore('foo, empty-block')}y{/if}\n${ignore('foo, empty-block')}\nend`);
add('evaluated', [NO_NODE, UNKNOWN, LEGACY_CODE, BIDI_IGNORE], true, 'The same words in comments that apply to a node, and in a comment before a text with a bidirectional control character', `<div>${ignore('foo, empty-block')} text <!-- c --><b></b><b></b></div>\n<div>${ignore('bar, avoid-is')} text\u202a</div>\n{#if true}${ignore('baz')}{#key 1}x{/key}{/if}`);
add('evaluated-style', [NO_NODE, UNKNOWN, LEGACY_CODE], true, 'The words of the comment directly before the `style` element are reported, although no node follows it', `<p>x</p>\n${ignore('foo, avoid-is')}\n\n<style>\n\tp { color: red; }\n</style>`);
add('evaluated-style-text', [NO_NODE], true, 'With text between them the comment is not the comment of the `style` element, and it applies to nothing', `<p>x</p>\n${ignore('foo, avoid-is')}\ny\n<style>\n\tp { color: red; }\n</style>`);
add('unknown-ignored', [UNKNOWN, LEGACY_CODE, SUPPRESS], true, 'The warnings about words are suppressed by a comment before an enclosing node, not by the comment itself or its neighbor', `${ignore('unknown_code')}\n<div>${ignore('foo, avoid-is')}<b></b></div>\n${ignore('unknown_code')}${ignore('foo')}<b></b>\n${ignore('unknown_code, foo')}<b></b>`);

// ---- bidirectional control characters --------------------------------------------------------------
const B = 'bidirectional_control_characters';
add('bidi-runs', [BIDI], true, 'One warning for each maximal run, in a text node and in text parts of attribute and style directive values, also from character references', `<p title="\u202aa\u202e\u2066b{1}&#x2069;" class='c' style:color="\u202a{1}">\u202aa\u202b\u202c\u202d\u202e\u2066\u2067\u2068\u2069b\u2066</p>`);
add('bidi-limits', [BIDI, BIDI_JS], true, 'The code points before and after the two ranges are not reported', script('let a = "\u2029\u202f\u2065\u206a\u200e\u200f\\u2029\\u202f";', '<p title="\u202f\u2065">\u2029\u202f\u2065\u206a\u200e\u200f</p>\n<p>{a}</p>'));
add('bidi-js', [BIDI_JS], true, 'One warning for each string literal and template literal element, by its value, in both scripts and in the markup; not for regular expressions, comments and identifiers', `${script("export const m = ['', 'a\u202ab\u202a', '', '\\u2066'];", '', ' module')}\n\n${script("let a = { '': 0, '\u2069': 1 };\nlet b = [``, `\u202a${''}x${''}\\u202e`, /\u202a/, '\\\\u202a', String.raw`\\\\u202a`];\n// \u202a\nlet c = '';", "<p title={'x' + '\u202a'} class=\"{''}\">{a}{b}{c}{m}{''}{'\u202a'}</p>")}`);
add('bidi-ignore', [BIDI_IGNORE], true, 'A comment anywhere before a text node in its fragment, after other nodes too, or before an enclosing node, suppresses the warning', `<div>${ignore(B)}<b></b>\u202aa{1}\u202ab<i></i>{#if 1}x{/if}\u202a</div>\n${ignore(B)}<div title="\u202a">\u202a<b>\u202a{'\u202a'}</b>{#if 1}\u202a{/if}</div>\n<div>${ignore(`a11y_hidden, ${B}`)}\u202a</div>`);
add('bidi-ignore-fails', [BIDI_IGNORE], true, 'A comment after the text node, in an enclosing or nested fragment, with other codes, or for the attribute of a later element, does not suppress the warning', `<div>\u202aa${ignore(B)}</div>\n<div>${ignore(B)}<b></b><i>\u202a</i><i title="\u202a"></i></div>\n<div><b>${ignore(B)}</b>\u202a</div>\n<div>${ignore('a11y_hidden')}\u202a</div>\n<div><!-- ${B} -->\u202a</div>`);
add('bidi-ignore-legacy', [BIDI_IGNORE, LEGACY_LIST], false, 'In legacy mode the code with `-` anywhere in the comment suppresses the warning of a later text', `<div>${ignore('foo bidirectional-control-characters')}<b></b>\u202a</div>\n<div>\u202a${ignore(B)}</div>`);

// ---- the table for the comparison with the reference -----------------------------------------------
/** @type {Array<{ source: string, runes: boolean }>} */
const TABLE = [];
for (const runes of [true, false]) {
	const push = (/** @type {string} */ source) => TABLE.push({ source, runes });
	for (const before of ['', ' ', '\n', '\u00a0', '\u200b', '\u0085', 'x']) for (const after of [' ', '\t', '\v', '\f', '\u2028', '\u1680', '\u180e', '\u0085', '', ':', '-']) push(`<!--${before}svelte-ignore${after}${IMG}--><img>`);
	for (const a of [IMG, 'a11y-missing-attribute', 'foo', 'avoid-is', 'a11y_hidden']) for (const between of [',', ' ', ', ', ' ,', ';', '\n', ',,', '.', 'é', '$', '-', ',\u00a0']) for (const b of [IMG, 'a11y-missing-attribute', 'foo', '']) push(`${ignore(`${a}${between}${b}`)}<img>`);
	const PARTS = [ignore(IMG), '<!-- c -->', 'x', ' ', '<b></b>', '{1}', '\u202a', ignore(B), ignore('foo')];
	for (const a of PARTS) for (const b of PARTS) for (const c of PARTS) if ([a, b, c].some((x) => x.includes('svelte-ignore')) && `${a}${b}${c}` !== `${ignore(B)}${ignore('foo')}\u202a`) push(`${a}${b}${c}<img>`);
}
for (const between of ['', ' ', '\t', ' \t ', '\n', ' \n', ';', ' ; ', ',', '/* c */', '/* c */ ', ' /* c */ ', '\n/* c */', ' // c\n', '\u00a0', '\f']) {
	for (const after of ['', ' ', '\n', ' // d\n', '/**/']) {
		const c = `/* svelte-ignore ${S}, foo */`;
		TABLE.push({ source: script(`let s = $state(0);\nlet a = 1;${between}${c}${after}let b = s;`, '{a}{b}'), runes: true });
		if (!between.includes(';')) TABLE.push({ source: script(`let s = $state(0);\nlet b = Math.max(1,${between}${c}${after}s);\nlet d = [Math.max(1)${between}, ${c}${after}s];`, '{b}{d}'), runes: true });
	}
}
for (const a of [ignore(S), '<!-- c -->', 'x', '\n', '<b></b>', '']) for (const b of [ignore(S), '<!-- c -->', 'x', '\n', '<b></b>', '']) for (const c of ['', ' ', '\n\n', '\u00a0', 'x']) TABLE.push({ source: `${a}${b}${c}${script(BODY, '{a}')}`, runes: true });

// every code of Annex C, as it is and with `-` for `_`: a warning code, a legacy word or an unknown word
const CATALOGUE = fs.readFileSync(path.join(ROOT, 'spec/92-annex-c-diagnostics/02-catalogue.md'), 'utf8');
const CODES = [...new Set([...CATALOGUE.matchAll(/^\| `(\w+)` \|/gm)].map((m) => m[1]))];
if (CODES.length < 300) throw new Error('the catalogue of Annex C is not read');
for (const code of CODES) for (const word of [code, code.replaceAll('_', '-')]) TABLE.push({ source: `${ignore(word)}<b></b>`, runes: true });
// the white space of the regular expressions, and the code points next to it
for (const cp of [0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x20, 0xa0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007, 0x2008, 0x2009, 0x200a, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000, 0xfeff, 0x08, 0x0e, 0x1f, 0x85, 0x180e, 0x200b, 0x2060]) {
	const ch = String.fromCodePoint(cp);
	TABLE.push({ source: `<!--${ch}svelte-ignore ${IMG}--><img><!--svelte-ignore${ch}${IMG}--><img>`, runes: true });
}
// positions of comments (K) and of string literals (L) in the scripts and in the markup
const K = '/* svelte-ignore foo */';
const L = "'\u202a'";
for (const x of [`${K} import a from 'x'; a;`, `let ${K} a = 1; a;`, `let { ${K} a } = {}; a;`, `let { a: ${K} b } = {}; b;`, `function f(${K} a) { a; } f;`, `function ${K} f() {} f;`, `class ${K} A { ${K} a = 1; ${K} b() {} } A;`, `let a = { ${K} b: 1, d: ${K} 2 }; a;`, `let a = \`\${${K} 1}\`; a;`, `try { ${K} 1; } catch (${K} e) { e; }`, `for (${K} let i of ${K} []) i;`, `for (${K} let i = 0; ${K} i < 1; ${K} i++) i;`, `switch (${K} 1) { ${K} case ${K} 1: ${K} 2; }`, `let s = $derived(${K} 0); s;`, `$effect(${K} () => { ${K} 1; });`, `let { ${K} a = ${K} 1 } = $props(); a;`, `let a = async (${K} x) => { await ${K} x; }; a;`, `let a = 1 ? ${K} 2 : ${K} (3); a;`, `if (${K} (1)) ${K} 2; else ${K} 3;`, `while (${K} ((0))) 1;`, `new ${K} (Map)(${K} ([]));`, `let a = b(${K} (c), d, ${K} (e))((f)); a;`, `let a = x.${K} y; a;`, `let a = [(1 /* c */ ), ${K} 2]; a;`, `let a = ${K} (b)(1); a;`, `let a = () => ${K} ({}); a;`, `let a = import(${L}); a;`, `let a = { ${L}: 1 }; a;`, `class A { ${L} = 1; } A;`, `let a = \`\${${L}}\`; a;`, `${L};`, `let { ${L}: a } = {}; a;`]) TABLE.push({ source: script(x), runes: true });
for (const x of [`${K} export let a = 1;`, `export ${K} const a = 1;`, `let a = 1; export { ${K} a };`, `export { a } from ${L};`, `export * from ${L};`]) TABLE.push({ source: script(x, '', ' module'), runes: true });
for (const x of [`{@render f(${K} 1)}`, `{@render f(${K} (1))}`, `{#snippet f(${K} a = ${K} 1)}{a}{/snippet}`, `{#each ${K} (b) as x (${K} x)}{x}{/each}`, `{#each ${K} b as x (${K} (x))}{x}{/each}`, `{#await ${K} (b)}x{/await}`, `{#if 1}{@const x = ${K} (b)}{x}{/if}`, `{#if ${K} 1}x{:else if ${K} (2)}y{/if}`, `{#key ${K} (b)}x{/key}`, `{@html ${K} (b)}`, `{@debug ${K} b}`, `<p {@attach ${K} (b)}></p>`, `<p {...${K} (b)}></p>`, `<p title={${K} (b)}></p>`, `<p title="a{${K} b}"></p>`, `<p use:f={${K} (b)}></p>`, `<p class:f={${K} b} style:a={${K} b}></p>`, `<svelte:element this={${K} b} />`, `<svelte:element ${K} this={${K} (b)} />`, `<svelte:component this={${K} b} />`, `<svelte:boundary onerror={${K} b}>x</svelte:boundary>`, `<svelte:window onclick={${K} b} />`, `{${K} (f)(a)}`, `{f((${K} a))}`, `<p title="a" ${K}>x</p>`, `{@render f(${L})}`, `{#snippet f(a = ${L})}{a}{/snippet}`, `<svelte:element this={${L}} />`, `<svelte:element this=${L} />`, `<svelte:element this="\u202a" />`, `<p {@attach () => ${L}}></p>`, `<svelte:options customElement={{ tag: 'x-a', props: { a: { attribute: ${L} } } }} />`]) TABLE.push({ source: x, runes: true });

// ---- the model -----------------------------------------------------------------------------------
const FILENAME = 'main.svelte';
/** The output of `check-ignores` for each source text. @param {Array<{ source: string, runes: boolean }>} list */
async function model(list) {
	const options = list.map((c) => ({ runes: c.runes }));
	const convs = list.map((c, k) => convert(c.source, options[k]));
	const items = list.map((c, k) => {
		const item = astItem(c.source, { fragments: convs[k].syntax.fragments });
		return { ...item, declarations: declarations(c.source, item) };
	});
	const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
	const inputs = list.map((c, k) => {
		if (!asts[k].ok) throw new Error(`the model does not parse ${JSON.stringify(c.source)}: ${JSON.stringify(asts[k].error)}`);
		const component = asts[k].component;
		const rk = rekey(component, convs[k].syntax, convs[k].static);
		const input = codesInput({ ...convs[k], component, syntax: rk.syntax, static: rk.static }, c.source, options[k], { filename: FILENAME, warnings: [] });
		const { renderer, text } = a11yExtras(input.component, options[k], []);
		return { ...input, es: extInput(input, c.source).es, renderer, text, side: sideTable(c.source), js: jsFacts(c.source) };
	});
	const outs = run('check-ignores', inputs);
	return outs.map((/** @type {any} */ o, /** @type {number} */ k) => {
		const at = JSON.stringify(list[k].source);
		if (o.error) throw new Error(`${at}: ${o.error}`);
		if (!o.spansNested) throw new Error(`the spans are not nested: ${at}`);
		const errors = o.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error');
		if (errors.length) throw new Error(`${at}: the model reports ${JSON.stringify(errors)}`);
		return o.diagnostics.map((/** @type {any} */ d) => d.code).sort();
	});
}

/** The warnings of the reference. @param {{ source: string, runes: boolean }} c */
function reference({ source, runes }) {
	try {
		return compile(source, { filename: FILENAME, runes }).warnings.map((w) => w.code).sort();
	} catch (e) {
		return [`error: ${/** @type {any} */ (e).code ?? /** @type {any} */ (e).message}`];
	}
}

/** Whether the source text of a row of the table is a component. @param {{ source: string }} c */
function valid({ source }) {
	try {
		return !!parse(source, { modern: true });
	} catch {
		return false;
	}
}

const all = [...CASES, ...TABLE.filter(valid)];
const outs = await model(all);
let differences = 0;
all.forEach((c, k) => {
	// a string value without the code points resets the state that the reference keeps (sec-annex-f-bidi)
	if (k >= CASES.length) reference({ source: "{''}", runes: true });
	const ref = reference(c);
	if (JSON.stringify(ref) === JSON.stringify(outs[k])) return;
	differences++;
	console.error(`the model and the reference differ for ${/** @type {any} */ (c).name ?? ''} (runes: ${c.runes})\n${c.source}\nmodel:     ${outs[k]}\nreference: ${ref}\n`);
});
if (differences) {
	console.error(`${differences} of ${all.length} components differ`);
	process.exit(1);
}

// ---- the warnings without the comments -----------------------------------------------------------
/** The codes that the comments of a case suppress. @type {Record<string, string[]>} */
const SUPPRESSED = {
	'syntax-html-works': [IMG], 'syntax-js-works': [S], 'runes-list-works': [IMG], 'legacy-list-works': [IMG],
	'legacy-table': ['reactive_declaration_invalid_placement', 'block_empty', 'attribute_avoid_is', 'attribute_invalid_property_name', 'a11y_figcaption_parent', 'attribute_illegal_colon', 'bind_invalid_each_rest', 'export_let_unused'],
	'suppress-inside': [IMG, 'attribute_quoted', 'perf_avoid_nested_class'], 'suppress-nodes': [IMG, 'attribute_quoted', 'block_empty', 'slot_element_deprecated'],
	'between-works': [IMG], siblings: [IMG], 'script-works': [S, 'perf_avoid_inline_class'], 'script-markup': ['perf_avoid_nested_class', B], 'script-parentheses': [S],
	'trailing-not': [S], 'script-element-works': [S, 'perf_avoid_inline_class'], 'bidi-ignore': [B], 'bidi-ignore-legacy': [B]
};
const muted = CASES.filter((c) => SUPPRESSED[c.name]);
if (muted.length !== Object.keys(SUPPRESSED).length) throw new Error('SUPPRESSED names a case that does not exist');
const loud = await model(muted.map((c) => ({ source: c.source.replaceAll(/svelte-ignore/gi, 'svelte-ignored'), runes: c.runes })));
muted.forEach((c, k) => {
	const count = (/** @type {string[]} */ list, /** @type {string} */ code) => list.filter((w) => w === code).length;
	for (const code of SUPPRESSED[c.name]) if (count(loud[k], code) <= count(outs[CASES.indexOf(c)], code)) throw new Error(`${c.name}: the comments suppress no ${code}`);
});

// ---- the tests -----------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
CASES.forEach((c, k) => {
	const warnings = outs[k];
	if (/-works$/.test(c.name) && warnings.some((/** @type {string} */ w) => [IMG, S].includes(w))) throw new Error(`${c.name}: ${warnings}`);
	if (/-fails(-|$)/.test(c.name) && !warnings.length) throw new Error(`${c.name}: no warnings`);
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/02-markup-05.js from the Lean model of the static semantics
// (formal/lean/SvelteStatic/Pkg02Markup05*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.what} (generated from the Lean model)`)},
	kind: '${warnings.length ? 'compile-warning' : 'compile'}',
	compileOptions: { runes: ${c.runes} },
	warnings: ${JSON.stringify(warnings)}
});
`
	);
});

// ---- the files -----------------------------------------------------------------------------------
if (new Set(CASES.map((c) => c.name)).size !== CASES.length) throw new Error('two cases have the same name');
const present = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
if (check) {
	/** @type {string[]} */
	const problems = present.filter((f) => !files.has(f)).map((f) => `extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${CASES.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${KEY}: ${CASES.length} tests written, ${all.length} components compared with the reference`);
}
