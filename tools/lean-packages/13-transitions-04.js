#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-13-transitions-04) for transitions inside the
 * reactivity model from the Lean model: `svelte-model transition-context`
 * (formal/lean/SvelteRender/Pkg13Transitions04*.lean).
 *
 * A scenario is a template of elements (with transition directives, `bind:this`, event attributes and
 * listeners added by an attachment) in if, key, each and `<svelte:element>` blocks, error boundaries and
 * child components with `$effect`s; and operations: flushes that write state variables, the end of all
 * animations (`settle`), and `addEventListener` calls. The code of function references, parameters
 * expressions, transition functions, handlers and effects is a list of reads (of state, of deriveds, of
 * the variable of a `bind:this`), `$effect.tracking()` calls, `$effect()` calls (which throw without an
 * active effect: the part of the context that `$effect.tracking()` does not show), and possibly a `throw`.
 * The component and the input of the model are written from the same description.
 *
 * After the mount and each operation the test compares what user code observed (sorted: the order of the
 * code of different transitions in one flush is implementation-defined), the calls of the handlers of
 * transition events for each target element (in order) with the attributes of the event, the elements in the
 * document, and the number of failed boundaries.
 *
 * The implementation wraps the handlers of event attributes itself, so only the listeners of an attachment
 * show the context in which a run without delay and duration dispatches its events inside a flush.
 *
 * Families: hand-written scenarios, one or two for each requirement (SCENARIOS), and random-*.
 *
 *   node tools/lean-packages/13-transitions-04.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-13-transitions-04';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} */
const files = new Map();

/**
 * @typedef {['read', number] | ['der', number] | ['bread', number] | ['track'] | ['owner']} Act
 * @typedef {{ code?: Act[], throws?: true | number }} Part
 * @typedef {{ in?: boolean, out?: boolean, global?: boolean, ref?: Part, params?: Part, fn?: Part, delay?: number, dur?: number }} Dir
 * @typedef {{ id: number, code?: Act[] }} Handler
 * @typedef {{ id: number, dyn?: boolean, bind?: number, dirs?: Dir[], attrs?: [string, Handler][], natives?: [string, boolean, Handler][] }} El
 * @typedef {{ el: El, kids?: Node_[] } | { blk: 'if' | 'key' | 'each' | 'dyn', x: number, kids: Node_[] } | { bnd: boolean, kids: Node_[] } | { comp: Act[][], kids: Node_[] } | { txt: Act[] }} Node_
 * @typedef {{ flush: [number, number[]][] } | { settle: true } | { listen: [number | 'document', string, boolean, Handler] }} Op
 * @typedef {{ name: string, spec: string[], description: string, prog: Node_[], vars: number[][], ders?: number[][], ops: Op[] }} Scenario
 */

// ---- the component -------------------------------------------------------------------------------
const js = (/** @type {any} */ v) => JSON.stringify(v);

/** @param {Scenario} s @returns {Record<string, string>} */
function sources(s) {
	/** @type {Record<string, string>} */
	const out = {};
	/** @type {string[]} */
	const decls = [];
	let comps = 0;
	let binds = 0;
	const handler = (/** @type {Handler} */ h) => {
		decls.push(`export const h${h.id} = handler(${h.id}, ${js(h.code ?? [])});`);
		return `h${h.id}`;
	};
	/** @param {El} e @param {Set<string>} use */
	const attributes = (e, use) => {
		const parts = [`id="e${e.id}"`];
		(e.dirs ?? []).forEach((d, j) => {
			const name = `t${e.id}_${j}`;
			decls.push(`export const ${name} = directive(${e.id}, ${js({ ref: d.ref ?? {}, params: d.params ?? {}, fn: d.fn ?? {}, delay: d.delay ?? 0, duration: d.dur ?? 0 })});`);
			use.add(name);
			parts.push(`${d.in && d.out ? 'transition' : d.in ? 'in' : 'out'}:${name}.fn${d.global ? '|global' : ''}${d.params ? `={${name}.params}` : ''}`);
		});
		for (const [name, h] of e.attrs ?? []) {
			use.add(handler(h));
			parts.push(`${name}={h${h.id}}`);
		}
		if (e.natives?.length) {
			use.add('listeners');
			for (const n of e.natives) use.add(handler(n[2]));
			parts.push(`{@attach listeners([${e.natives.map(([t, c, h]) => `[${js(t)}, ${c}, h${h.id}]`).join(', ')}])}`);
		}
		if (e.bind !== undefined) {
			use.add('g');
			binds = Math.max(binds, e.bind + 1);
			parts.push(`bind:this={g.b${e.bind}}`);
		}
		return parts.join(' ');
	};
	/** @param {Node_[]} ns @param {string} tab @param {Set<string>} use @returns {string} */
	const nodes = (ns, tab, use) => ns.map((n) => tab + node(n, tab, use)).join('\n');
	/** @param {Node_} n @param {string} tab @param {Set<string>} use @returns {string} */
	const node = (n, tab, use) => {
		const kids = (/** @type {Node_[] | undefined} */ k, u = use) => (k?.length ? `\n${nodes(k, tab + '\t', u)}\n${tab}` : '');
		if ('el' in n) return `<div ${attributes(n.el, use)}>${kids(n.kids)}</div>`;
		if ('txt' in n) {
			use.add('run');
			return `<b>{run('effect', ${js(n.txt)})}</b>`;
		}
		if ('bnd' in n) return `<svelte:boundary>${kids(n.kids)}${n.bnd ? '{#snippet failed()}<i>failed</i>{/snippet}' : ''}</svelte:boundary>`;
		if ('comp' in n) {
			const name = `C${comps++}`;
			/** @type {Set<string>} */
			const own = new Set(n.comp.length ? ['run'] : []);
			const body = nodes(n.kids, '', own);
			out[`${name}.svelte`] = script(own, n.comp.map((c) => `	$effect(() => {\n		run('effect', ${js(c)});\n	});\n`).join('')) + body + '\n';
			use.add(name);
			return `<${name} />`;
		}
		use.add('look');
		if (n.blk === 'if') return `{#if look(${n.x}).length}${kids(n.kids)}{/if}`;
		if (n.blk === 'key') return `{#key look(${n.x})[0]}${kids(n.kids)}{/key}`;
		if (n.blk === 'each') return `{#each look(${n.x}) as k (k)}${kids(n.kids)}{/each}`;
		const { el, kids: inner } = /** @type {{ el: El, kids?: Node_[] }} */ (n.kids[0]);
		use.add('tags');
		return `<svelte:element this={tags[look(${n.x})[0]]} ${attributes(el, use)}>${kids(inner)}</svelte:element>`;
	};
	/** @param {Set<string>} use @param {string} rest */
	const script = (use, rest) => {
		const names = [...use].filter((n) => !/^C\d/.test(n)).sort();
		return (
			'<script>\n' +
			(names.length ? `	import { ${names.join(', ')} } from './trace.svelte.js';\n` : '') +
			[...use].filter((n) => /^C\d/.test(n)).map((c) => `	import ${c} from './${c}.svelte';\n`).join('') +
			(rest ? '\n' + rest : '') +
			'</script>\n\n'
		);
	};
	/** @type {Set<string>} */
	const use = new Set(['write', 'listen']);
	const body = nodes(s.prog, '', use);
	for (const op of s.ops) if ('listen' in op) handler(op.listen[3]);
	out['main.svelte'] = script(use, '	export { write, listen };\n') + body + '\n';
	const added = s.ops.flatMap((op) => ('listen' in op ? [op.listen[3].id] : []));
	const count = Math.max(binds, 1 + Math.max(-1, ...JSON.stringify(s.prog).matchAll(/\["bread",(\d+)\]/g).map((m) => Number(m[1]))));
	out['trace.svelte.js'] = `/** The state variables, the deriveds and the variables of \`bind:this\` (not reactive: see sec-annex-f-bind-this-outro). */
class State {
${s.vars.map((v, i) => `	v${i} = $state.raw(${js(v)});`).join('\n')}
${(s.ders ?? []).map((xs, i) => `	d${i} = $derived(${xs.map((x) => `this.v${x}.length`).join(' + ')});\n`).join('')}${Array.from({ length: count }, (_, i) => `	b${i};\n`).join('')}}
/** @type {any} */
export const g = new State();

/** The tag of a \`<svelte:element>\` for the first number of its variable. */
export const tags = [, 'p', 'section', 'span'];

/** Whether \`$effect\` creates an effect: it throws when there is no active effect. */
function owned() {
	try {
		$effect(() => {});
		return true;
	} catch {
		return false;
	}
}

/** Runs user code and logs what it observes. @param {string} who @param {any[][]} code */
export function run(who, code) {
	for (const [kind, n] of code) {
		if (kind === 'read') console.log(\`\${who} read \${n} \${JSON.stringify(g['v' + n])}\`);
		else if (kind === 'der') console.log(\`\${who} der \${n} [\${g['d' + n]}]\`);
		else if (kind === 'bread') console.log(\`\${who} bread \${n} \${g['b' + n]?.id ?? null}\`);
		else if (kind === 'track') console.log(\`\${who} track \${$effect.tracking()}\`);
		else console.log(\`\${who} owner \${owned()}\`);
	}
	return '';
}

/** Reads the variable of a block. @param {number} n */
export const look = (n) => {
	run('effect', [['read', n]]);
	return g['v' + n];
};

/** One evaluation of a transition directive. @param {number} id @param {number} n @param {any} part */
function part(id, n, { code = [], throws }) {
	run(\`trans e\${id} \${n}\`, code);
	if (throws === true || (throws !== undefined && g['v' + throws].length > 0)) throw new Error('thrown by a transition');
}

/** A transition directive: the function reference, the parameters expression, and the function. @param {number} id @param {any} d */
const directive = (id, d) => ({
	get fn() {
		part(id, 0, d.ref);
		return () => {
			part(id, 2, d.fn);
			return { delay: d.delay, duration: d.duration };
		};
	},
	get params() {
		part(id, 1, d.params);
		return {};
	}
});

/** @param {any} node */
const name = (node) => (node === document ? 'document' : node.id);

/** @param {number} id @param {any[][]} code */
const handler = (id, code) => (/** @type {any} */ e) => {
	console.log(\`event \${e.type} \${name(e.target)} h\${id} \${name(e.currentTarget)} \${e instanceof CustomEvent} \${e.bubbles} \${e.cancelable} \${e.composed} \${e.detail}\`);
	run(\`handler h\${id} \${name(e.currentTarget)}\`, code);
};

/** An attachment that adds listeners. @param {[string, boolean, (e: any) => void][]} list */
export const listeners = (list) => (/** @type {Element} */ node) => {
	for (const [type, capture, h] of list) node.addEventListener(type, h, capture);
};

${decls.join('\n')}

/** @type {Record<number, (e: any) => void>} */
const added = { ${added.map((n) => `${n}: h${n}`).join(', ')} };

/** Writes state variables. @param {[number, number[]][]} values */
export const write = (values) => {
	for (const [n, v] of values) g['v' + n] = v;
};

/** Adds a listener and returns a function that removes it. @param {EventTarget} target @param {string} type @param {boolean} capture @param {number} id */
export const listen = (target, type, capture, id) => {
	target.addEventListener(type, added[id], capture);
	return () => target.removeEventListener(type, added[id], capture);
};
`;
	return out;
}

// ---- the model -----------------------------------------------------------------------------------
/** @param {any} n */
const node = (n) => (typeof n === 'number' ? `e${n}` : String(n));

/** The expected observations of one operation. @param {any} o @param {Op | undefined} op */
function expected(o, op) {
	const code = o.code.map((/** @type {any[]} */ c) => {
		const who = c[0] === 'trans' ? `trans ${node(c[1])} ${c[2]}` : c[0] === 'handler' ? `handler h${c[1]} ${node(c[2])}` : 'effect';
		const [kind, a, b] = c.slice(c[0] === 'effect' ? 1 : 3);
		return kind === 'track' || kind === 'owner' ? `${who} ${kind} ${a}` : `${who} ${kind} ${a} ${kind === 'bread' ? node(b) : js(b)}`;
	});
	/** @type {Record<string, string[]>} */
	const events = {};
	for (const [type, target, h, current, custom, bubbles, cancelable, composed, detail] of o.events)
		(events[node(target)] ??= []).push(`${type} h${h} ${node(current)} ${custom} ${bubbles} ${cancelable} ${composed} ${detail}`);
	return {
		...(op === undefined ? {} : 'flush' in op ? { write: op.flush } : 'settle' in op ? { settle: true } : { listen: [op.listen[0] === 'document' ? 'document' : `#e${op.listen[0]}`, op.listen[1], op.listen[2], op.listen[3].id] }),
		code: code.sort(),
		events,
		present: o.present.map(node).sort(),
		failed: o.failed.length,
		...(o.halted ? { throws: true } : {})
	};
}

// ---- scenarios -----------------------------------------------------------------------------------
const ON = [1];
/** @type {Act} */
const track = ['track'];
/** @type {Act} */
const owner = ['owner'];
const read = (/** @type {number} */ x) => /** @type {Act} */ (['read', x]);
const der = (/** @type {number} */ d) => /** @type {Act} */ (['der', d]);
const bread = (/** @type {number} */ b) => /** @type {Act} */ (['bread', b]);
/** A directive with the same code in its three evaluations. @param {'both' | 'in' | 'out'} dir @param {Act[]} code @param {Partial<Dir>} [more] @returns {Dir} */
const all = (dir, code, more) => ({ in: dir !== 'out', out: dir !== 'in', ref: { code }, params: { code }, fn: { code }, ...more });
/** @param {El} e @param {Node_[]} [kids] @returns {Node_} */
const el = (e, kids) => ({ el: e, ...(kids ? { kids } : {}) });
/** @param {'if' | 'key' | 'each' | 'dyn'} blk @param {number} x @param {Node_[]} kids @returns {Node_} */
const block = (blk, x, kids) => ({ blk, x, kids });
/** @param {boolean} able @param {Node_[]} kids @returns {Node_} */
const boundary = (able, kids) => ({ bnd: able, kids });
const SLOW = { delay: 10, dur: 40 };
const TYPES = ['introstart', 'introend', 'outrostart', 'outroend'];
const settle = /** @type {Op} */ ({ settle: true });

/** @type {Scenario[]} */
const SCENARIOS = [
	{
		name: 'bind-this',
		spec: ['transition.params.bind-this'],
		description: 'The function reference, the parameters and the function of every first intro read the element through its bind:this variable: in nested elements, blocks, boundaries and child components, on mount and on updates',
		vars: [[], [1], [1, 2], ON, [1]],
		prog: [
			el({ id: 1, bind: 0, dirs: [all('both', [bread(0)])] }, [el({ id: 2, bind: 1, dirs: [all('in', [bread(1), bread(0)], SLOW)] })]),
			block('if', 0, [
				el({ id: 3, bind: 2, dirs: [all('both', [bread(2), bread(3)])] }, [
					boundary(true, [el({ id: 4, bind: 3, dirs: [all('in', [bread(3)], { global: true }), all('out', [bread(3)])] })]),
					{ comp: [[bread(4)]], kids: [el({ id: 5, bind: 4, dirs: [all('in', [bread(4), bread(5)], { global: true })] }, [block('key', 1, [el({ id: 6, bind: 5, dirs: [all('both', [bread(5)], { global: true, ...SLOW })] })])])] }
				])
			]),
			block('each', 2, [el({ id: 7, bind: 6, dirs: [all('in', [bread(6)], { global: true })] })]),
			block('dyn', 4, [el({ id: 8, dyn: true, bind: 7, dirs: [all('in', [bread(7)])] }, [el({ id: 9, bind: 8, dirs: [all('in', [bread(8), bread(7)])] })])])
		],
		ops: [{ flush: [[0, ON]] }, settle, { flush: [[1, [2]], [2, [1, 2, 3]]] }, settle, { flush: [[4, [2]], [0, []]] }, settle, { flush: [[0, ON]] }, settle]
	},
	{
		name: 'bind-this-shared',
		spec: ['transition.params.bind-this', 'bind.this.destroy'],
		description: 'Two elements with the same bind:this variable: the last one of the fragment that was assigned is what the transitions of both read; the variable becomes null when that one is destroyed',
		vars: [ON, []],
		prog: [
			block('if', 0, [el({ id: 1, bind: 0, dirs: [all('in', [bread(0)], { global: true })] }), el({ id: 2, bind: 0, dirs: [all('both', [bread(0)], { global: true })] })]),
			block('if', 1, [el({ id: 3, dirs: [all('both', [bread(0)])] })])
		],
		ops: [{ flush: [[0, []], [1, ON]] }, { flush: [[1, []]] }, { flush: [[0, ON]] }]
	},
	...(['if', 'key', 'each', 'dyn'].map((kind) => /** @type {Scenario} */ ({
		name: `untracked-${kind}`,
		spec: ['transition.fn.untracked', 'transition.events'],
		description: `The code of transitions and of the handlers of their events reads state and deriveds in ${kind === 'dyn' ? 'a <svelte:element>' : `an ${kind} block`} without dependencies: later writes run nothing again; $effect.tracking() is false in it and $effect() throws, and an effect has both`,
		vars: [kind === 'if' ? [] : [1], [1], [2], [3], ON],
		ders: [[1, 2], [2, 3]],
		prog: [
			block('if', 4, [
				block(/** @type {any} */ (kind), 0, [
					el({ id: 1, dyn: kind === 'dyn', dirs: [all('both', [read(1), der(0), track, owner], { global: true })], attrs: TYPES.map((t, i) => [`on${t}`, { id: i, code: [read(3), der(1), track, owner] }]), natives: TYPES.map((t, i) => [t, false, { id: 20 + i, code: [read(2), der(1), track, owner] }]) }, [
						el({ id: 2, dirs: [all('in', [read(1), track, owner], SLOW), all('out', [read(2), track, owner], SLOW)], natives: TYPES.map((t, i) => [t, false, { id: 10 + i, code: [read(2), track, owner] }]) })
					])
				]),
				{ txt: [track, read(3)] },
				{ comp: [[track, owner, der(0)]], kids: [] }
			])
		],
		ops: [
			{ flush: [[0, kind === 'each' ? [1, 2] : [2]]] }, settle, { flush: [[1, [2, 3]], [2, []]] }, { flush: [[3, [5, 6]]] },
			{ flush: [[0, kind === 'key' || kind === 'dyn' ? [3] : []]] }, settle, { flush: [[1, [4]], [2, [4]]] }, { flush: [[3, [7]]] }, { flush: [[4, []]] }, { flush: [[1, []], [3, []]] }
		]
	}))),
	{
		name: 'untracked-resumed',
		spec: ['transition.fn.untracked'],
		description: 'Transitions requested again by a block that shows its content again during the outro also read without dependencies',
		vars: [ON, [1]],
		prog: [block('if', 0, [el({ id: 1, dirs: [all('in', [read(1), track, owner]), all('out', [read(1), track, owner], SLOW)] })])],
		ops: [{ flush: [[0, []]] }, { flush: [[0, ON]] }, { flush: [[1, [2]]] }, { flush: [[0, []], [1, [3]]] }, settle, { flush: [[1, [4]]] }]
	},
	...[0, 1, 2].map((part) => {
		/** @param {number} x @returns {Partial<Dir>} */
		const boom = (x) => ({ [['ref', 'params', 'fn'][part]]: { code: [track], throws: x } });
		return /** @type {Scenario} */ ({
			name: `error-${['reference', 'params', 'function'][part]}`,
			spec: ['transition.fn.error'],
			description: `An exception of the ${['function reference', 'parameters expression', 'transition function'][part]}: of an intro, for the nearest boundary around the element that can handle errors; of an outro, for the one around the block that removes the content`,
			vars: [[], [], ON, [], ON, ON, []],
			prog: [
				// intros: a boundary in the new content, one around the block, and one that cannot handle errors
				boundary(true, [el({ id: 1 }), block('if', 0, [el({ id: 2 }), boundary(true, [el({ id: 3 }), boundary(false, [el({ id: 4, dirs: [all('in', [], boom(1))] })])])])]),
				boundary(true, [el({ id: 5 }), block('if', 0, [el({ id: 6, dirs: [all('in', [], boom(1))] }), boundary(true, [el({ id: 7 })])])]),
				// outros: the boundary in the removed content does not get the exception
				boundary(true, [el({ id: 8 }), boundary(false, [block('if', 2, [boundary(true, [el({ id: 9, dirs: [all('out', [], boom(3))] })])])])]),
				// a global outro: the boundary around the outer block
				boundary(true, [el({ id: 10 }), block('if', 4, [boundary(true, [block('if', 5, [el({ id: 11, dirs: [all('out', [], { global: true, ...boom(6) })] })])])])]),
				el({ id: 12 })
			],
			ops: [{ flush: [[0, ON]] }, { flush: [[0, []]] }, { flush: [[0, ON], [1, ON]] }, { flush: [[2, []], [3, ON]] }, { flush: [[4, []], [6, ON]] }, settle]
		});
	}),
	{
		name: 'error-uncaught-intro',
		spec: ['transition.fn.error'],
		description: 'An exception of an intro without a boundary that can handle errors around the target is thrown by flushSync()',
		vars: [[]],
		prog: [boundary(true, [el({ id: 1 })]), boundary(false, [block('if', 0, [el({ id: 2, dirs: [{ in: true, fn: { throws: true } }] })])])],
		ops: [{ flush: [[0, ON]] }]
	},
	{
		name: 'error-uncaught-outro',
		spec: ['transition.fn.error'],
		description: 'An exception of an outro without a boundary around the block is thrown by flushSync(), although the removed content has a boundary',
		vars: [ON],
		prog: [boundary(true, [el({ id: 1 })]), block('if', 0, [boundary(true, [el({ id: 2, dirs: [{ out: true, params: { throws: true } }] })])])],
		ops: [{ flush: [[0, []]] }]
	},
	{
		name: 'error-resumed',
		spec: ['transition.fn.error'],
		description: 'An exception of an intro that a block requests because it shows its content again during the outro is thrown by the update of the block: the boundary in the content does not get it',
		vars: [ON, []],
		prog: [boundary(true, [el({ id: 1 }), block('if', 0, [boundary(true, [el({ id: 2, dirs: [{ in: true, fn: { throws: 1 } }, { out: true, ...SLOW }] })])])])],
		ops: [{ flush: [[0, []]] }, { flush: [[0, ON], [1, ON]] }]
	},
	{
		name: 'error-components',
		spec: ['transition.fn.error'],
		description: 'Boundaries around and inside child components, each items and key blocks receive the exceptions of the transitions nearest to them; other boundaries keep their content',
		vars: [[1], [1], [], ON],
		prog: [
			boundary(true, [el({ id: 1 }), { comp: [], kids: [block('each', 0, [boundary(true, [el({ id: 2, dirs: [{ in: true, out: true, global: true, fn: { throws: 2 } }] })])])] }]),
			boundary(true, [el({ id: 3 }), block('key', 1, [{ comp: [], kids: [boundary(true, [el({ id: 4, dirs: [{ in: true, global: true, params: { throws: 2 } }] })])] }])])
		],
		ops: [{ flush: [[0, [1, 2]], [1, [2]], [2, ON]] }, { flush: [[0, [2]]] }]
	},
	{
		name: 'events',
		spec: ['transition.events', 'transition.events.handlers'],
		description: 'Event attributes, listeners of an attachment and listeners added later receive the transition events as CustomEvents created without options (they do not bubble, are not cancelable and not composed, and have no detail): capture listeners around the target run, the others do not',
		vars: [[], [9]],
		prog: [
			el({ id: 1, attrs: TYPES.flatMap((t, i) => /** @type {[string, Handler][]} */ ([[`on${t}`, { id: 10 + i }], [`on${t}capture`, { id: 20 + i, code: [read(1), track] }]])), natives: TYPES.map((t, i) => [t, true, { id: 30 + i }]) }, [
				block('if', 0, [
					el({ id: 2, dirs: [{ in: true, out: true, ...SLOW }], attrs: TYPES.flatMap((t, i) => /** @type {[string, Handler][]} */ ([[`on${t}`, { id: 40 + i, code: [read(1), track] }], [`on${t}capture`, { id: 50 + i }]])), natives: TYPES.flatMap((t, i) => /** @type {[string, boolean, Handler][]} */ ([[t, false, { id: 60 + i, code: [track] }], [t, true, { id: 70 + i }]])) }, [
						el({ id: 3, dirs: [{ in: true, out: true }], natives: TYPES.map((t, i) => [t, false, { id: 80 + i, code: [read(1), track, owner] }]) })
					])
				])
			])
		],
		ops: [
			...TYPES.flatMap((t, i) => /** @type {Op[]} */ ([{ listen: ['document', t, false, { id: 90 + i }] }, { listen: ['document', t, true, { id: 100 + i }] }])),
			{ flush: [[0, ON]] }, settle, { listen: [2, 'outrostart', false, { id: 110, code: [read(1), track] }] }, { listen: [3, 'outroend', true, { id: 111 }] }, { flush: [[0, []]] }, settle, { flush: [[1, []]] }
		]
	}
];

// ---- random scenarios ----------------------------------------------------------------------------
/** @param {number} seed */
function rng(seed) {
	let a = seed;
	return () => {
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}
/** @param {number} seed @returns {Scenario} */
function random(seed) {
	const r = rng(seed);
	const n = (/** @type {number} */ k) => Math.floor(r() * k);
	let id = 0;
	let h = 0;
	let b = 0;
	// v0, v1: conditions; v2: keys; v3: a list; v4, v5: values; v6: throws
	const code = () => /** @type {Act[]} */ (Array.from({ length: n(3) }, () => [track, read(4), read(5), der(0), bread(Math.max(0, b - 1)), bread(n(b + 1)), owner][n(7)]));
	const part = (/** @type {number} */ p) => /** @type {Part} */ ({ code: code(), ...(n(p) ? {} : { throws: 6 }) });
	/** @returns {Dir[]} */
	const dirs = () => {
		const d = () => ({ ref: part(9), ...(n(2) ? { params: part(9) } : {}), fn: part(9), ...(n(2) ? SLOW : {}), ...(n(2) ? { global: true } : {}) });
		return [[{ in: true, ...d() }], [{ out: true, ...d() }], [{ in: true, out: true, ...d() }], [{ in: true, ...d() }, { out: true, ...d() }]][n(4)];
	};
	/** @returns {El} */
	const start = () => ({
		id: ++id,
		...(n(3) ? { bind: b++ } : {}),
		dirs: dirs(),
		attrs: [...new Set([TYPES[n(4)], TYPES[n(4)] + 'capture'])].map((t) => [`on${t}`, { id: ++h, code: code() }]),
		...(n(2) ? { natives: [[TYPES[n(4)], n(2) === 0, { id: ++h, code: code() }]] } : {})
	});
	/** @param {number} depth @returns {Node_[]} */
	const nodes = (depth) => {
		const inner = () => (depth === 0 ? [] : nodes(depth - 1));
		const wrap = (/** @type {Node_[]} */ ns) => /** @type {Node_[]} */ ([[boundary(true, ns)], [boundary(false, ns)], [{ comp: [[der(0), owner]], kids: ns }], ns][n(4)]);
		const e = el(start(), n(2) ? [{ txt: [read(4 + n(2))] }] : inner());
		if (depth === 0) return wrap([e]);
		const k = n(5);
		const x = [0, 1, 2, 3][Math.min(k, 3)];
		if (k === 4) return wrap([block('dyn', 2, [el({ ...start(), dyn: true }, inner())])]);
		return wrap([e, block(/** @type {const} */ (['if', 'if', 'key', 'each'])[k], x, inner())]);
	};
	const prog = [boundary(true, [block('if', 0, nodes(2)), ...nodes(1)]), ...nodes(1)];
	/** @type {Record<number, number[]>} */
	const state = { 0: [], 1: ON, 2: [1], 3: [1, 2], 4: [4], 5: [5], 6: [] };
	const vars = Object.values(state);
	/** @type {Op[]} */
	const ops = [];
	for (let i = 0; i < 9; i++) {
		/** @type {Record<number, number[]>} */
		const set = {};
		for (let j = 0; j < 2; j++) {
			const v = n(6);
			const now = state[v];
			set[v] = v < 2 ? (now.length ? [] : ON) : v === 2 ? [(now[0] % 3) + 1] : v === 3 ? (now.length === 2 ? [2, 3, 1] : now.length ? [] : [1, 2]) : now.length === 1 ? [now[0], 7] : [now[0] + 1];
		}
		if (i === 6) set[6] = ON;
		Object.assign(state, set);
		ops.push({ flush: Object.entries(set).map(([v, x]) => [Number(v), x]) });
		// the model has no progress: a run that reverses another one before its start would end at once
		ops.push(settle);
	}
	return {
		name: `random-${seed}`,
		spec: ['transition.params.bind-this', 'transition.fn.untracked', 'transition.fn.error', 'transition.events', 'transition.events.handlers'],
		description: 'A random template and random operations',
		vars,
		ders: [[4, 5]],
		prog,
		ops
	};
}
const RANDOM = 10;

// ---- the tests -----------------------------------------------------------------------------------
const scenarios = [...SCENARIOS, ...Array.from({ length: RANDOM }, (_, i) => random(i + 1))];
if (new Set(scenarios.map((s) => s.name)).size !== scenarios.length) throw new Error('two scenarios have the same name');
const inputs = scenarios.map((s) => ({ prog: s.prog, ders: s.ders ?? [], intro: true, env: s.vars.map((v, i) => [i, v]), ops: s.ops }));
const outs = JSON.parse(execFileSync(BIN, ['transition-context'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));
for (const [i, s] of scenarios.entries()) {
	if (outs[i].error || !outs[i].ops) throw new Error(`${s.name}: ${js(outs[i])}`);
	const steps = outs[i].ops.map((/** @type {any} */ o, /** @type {number} */ k) => expected(o, k ? s.ops[k - 1] : undefined));
	if (steps[0].throws) throw new Error(`${s.name}: mount throws`);
	const end = steps.findIndex((/** @type {any} */ o) => o.throws);
	if (end !== -1) steps.length = end + 1;
	for (const [f, text] of Object.entries(sources(s))) files.set(`${s.name}/${f}`, text);
	files.set(
		`${s.name}/test.js`,
		`// Generated by tools/lean-packages/13-transitions-04.js from the Lean model
// (formal/lean/SvelteRender/Pkg13Transitions04.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/** For the mount and each operation: what user code observed (sorted), the calls of handlers for each target of a
 *  transition event, and afterwards the elements in the document and the number of failed boundaries.
 *  @type {any[]} */
const steps = [
${steps.map((/** @type {any} */ o) => '\t' + js(o)).join(',\n')}
];

export default defineTest({
	spec: ${js(s.spec)},
	description: ${js(`${s.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client'],
${steps.some((/** @type {any} */ x) => x.throws) ? '\tisolate: true, // the exception leaves the flush of svelte 5.59.2, which leaves its batch behind and runs it in later tests\n' : ''}
	test({ target, document, instance, assert, flushSync, raf, logs }) {
		let start = 0;
		let now = 0;
		/** Removes the listeners of the document. @type {(() => void)[]} */
		const undo = [];
		for (const [i, step] of steps.entries()) {
			const at = 'step ' + i + ': ';
			if (step.write) {
				instance.write(step.write);
				if (step.throws) assert.throws(() => flushSync(), /thrown by a transition/, at + 'the exception leaves the flush');
				else flushSync();
			} else if (step.listen) {
				const [node, type, capture, id] = step.listen;
				undo.push(instance.listen(node === 'document' ? document : target.querySelector(node), type, capture, id));
			} else if (step.settle) for (let k = 0; k < 8; k++) raf.tick((now += 10));
			const lines = logs.slice(start).map(String);
			start = logs.length;
			assert.deepEqual(lines.filter((l) => !l.startsWith('event ')).sort(), step.code, at + 'what user code observes');
			/** @type {Record<string, string[]>} */
			const events = {};
			for (const l of lines) {
				const m = /^event (\\S+) (\\S+) (.*)$/.exec(l);
				if (m) (events[m[2]] ??= []).push(m[1] + ' ' + m[3]);
			}
			assert.deepEqual(events, step.events, at + 'transition events');
			if (step.throws) return;
			assert.deepEqual([...target.querySelectorAll('[id]')].map((e) => e.id).sort(), step.present, at + 'elements');
			assert.equal(target.querySelectorAll('i').length, step.failed, at + 'failed boundaries');
		}
		for (const f of undo) f();
	}
});
`
	);
}

// ---- write or check ------------------------------------------------------------------------------
/** @param {string} dir @returns {string[]} */
const walk = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? walk(path.join(dir, e.name)) : [path.join(dir, e.name)])) : []);
const present = walk(OUT).map((f) => path.relative(OUT, f).split(path.sep).join('/')).filter((f) => !f.split('/').includes('_output'));
const stale = present.filter((f) => !files.has(f));
if (check) {
	const wrong = [...files].filter(([f, text]) => !present.includes(f) || fs.readFileSync(path.join(OUT, f), 'utf8') !== text).map(([f]) => f);
	for (const f of [...wrong, ...stale]) console.error(`out of date: ${KEY}/${f}`);
	if (wrong.length || stale.length) process.exit(1);
} else {
	for (const f of stale) fs.rmSync(path.join(OUT, f));
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
}
console.log(`${KEY}: ${[...files.keys()].filter((f) => f.endsWith('/test.js')).length} tests${check ? ' are up to date' : ''}`);
