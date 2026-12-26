import { mount, untrack } from 'svelte';
import { on } from 'svelte/events';

/** The components and renderers by name. */
export const COMPONENTS = {};
export const ELEMENTS = [0, 1, 2].map((n) => ({ type: 'element', name: 'element ' + n }));

class Cell {
	value = $state.raw(0);
}
let offs = [];
let effects = [];
export function reset() {
	offs = [];
	effects = [];
}
/** Makes the i-th effect run its code. */
export const start = (i) => (effects[i].value += 1);

/** Runs code; its result is what the component renders in its template. */
export function exec(ops) {
	for (const [op, a, b, ...rest] of ops) {
		if (op === 'on') offs.push(on(ELEMENTS[a], b, ...rest));
		else if (op === 'off') offs[a]();
		else if (op === 'child') return { Component: COMPONENTS[a].Component, ops: b };
		else if (op === 'under') {
			const { Component, renderer } = COMPONENTS[a];
			mount(Component, { target: renderer.createFragment(), renderer, props: { ops: b } });
		} else {
			const cell = new Cell();
			let done = false;
			effects.push(cell);
			$effect(() => {
				if (cell.value === 0 || done) return;
				done = true;
				untrack(() => exec(a));
			});
		}
	}
	return null;
}
