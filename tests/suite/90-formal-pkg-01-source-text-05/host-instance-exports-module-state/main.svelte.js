import { mount, flushSync } from 'svelte';
import { item, log, show } from './log.js';
item('main.svelte.js', 'module', 0);
import Child from './Child.svelte';
item('main.svelte.js', 'module', 1);
let a;
item('main.svelte.js', 'module', 2);
let b;
import * as namespace0 from './Child.svelte';
import * as namespace1 from './lib.js';

const targets = [];
function create(component) {
	const target = document.body.appendChild(document.createElement('div'));
	targets.push(target);
	return mount(component, { target });
}
export const ops = [
	() => {
		const exports = create(Child);
		flushSync();
		a = exports;
		flushSync();
	},
	() => {
		const exports = create(Child);
		flushSync();
		b = exports;
		flushSync();
	},
	() => {
		log(a.value + ' ' + b.second);
	},
	() => {
		a.kept.v = 2;
	},
	() => {
		flushSync();
	},
	() => {
		b.kept = { v: 3 };
	},
	() => {
		flushSync();
	},
	() => {
		a.kept.v += 1;
	},
	() => {
		flushSync();
	},
	() => {
		log(b.kept.v);
	},
	() => {
		a.up();
	},
	() => {
		log(a.common + ' ' + b.common);
	},
	() => {
		flushSync();
	},
	() => {
		b.common = 10;
	},
	() => {
		flushSync();
	},
	() => {
		log(a.common);
	}
];
/** The texts of every instance. */
export const texts = () => targets.map((target) => [...target.querySelectorAll('p')].map((p) => p.textContent));
/** The names of the exports of the other modules. */
export const keys = () => ({ 'Child.svelte': Object.keys(namespace0).sort(), 'lib.js': Object.keys(namespace1).sort() });
/** The names among `names` that are properties of each instance exports object. */
export const properties = (names) => [a, b].map((exports) => names.filter((name) => name in exports));
