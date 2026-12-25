import { mount, flushSync } from 'svelte';
import { item, log, show } from './log.js';
item('main.svelte.js', 'module', 0);
import A from './A.svelte';
item('main.svelte.js', 'module', 1);
import B from './B.svelte';
item('main.svelte.js', 'module', 2);
import { store } from './store.svelte.js';
item('main.svelte.js', 'module', 3);
import { other } from './again.js';
item('main.svelte.js', 'module', 4);
let a;
item('main.svelte.js', 'module', 5);
let a2;
item('main.svelte.js', 'module', 6);
let b;
item('main.svelte.js', 'module', 7);
log(store === other.link);
import * as namespace0 from './store.svelte.js';
import * as namespace1 from './again.js';
import * as namespace2 from './A.svelte';
import * as namespace3 from './B.svelte';

const targets = [];
function create(component) {
	const target = document.body.appendChild(document.createElement('div'));
	targets.push(target);
	return mount(component, { target });
}
export const ops = [
	() => {
		const exports = create(A);
		flushSync();
		a = exports;
		flushSync();
	},
	() => {
		const exports = create(A);
		flushSync();
		a2 = exports;
		flushSync();
	},
	() => {
		const exports = create(B);
		flushSync();
		b = exports;
		flushSync();
	},
	() => {
		a.inc();
	},
	() => {
		flushSync();
	},
	() => {
		b.deep('y');
	},
	() => {
		flushSync();
	},
	() => {
		b.deep('y');
	},
	() => {
		flushSync();
	},
	() => {
		b.whole({ t: 'z' });
	},
	() => {
		flushSync();
	},
	() => {
		store.in.t = 'w';
	},
	() => {
		flushSync();
	},
	() => {
		a2.inc();
	},
	() => {
		store.n += 10;
	},
	() => {
		flushSync();
	},
	() => {
		log(other.link.n);
	}
];
/** The texts of every instance. */
export const texts = () => targets.map((target) => [...target.querySelectorAll('p')].map((p) => p.textContent));
/** The names of the exports of the other modules. */
export const keys = () => ({ 'store.svelte.js': Object.keys(namespace0).sort(), 'again.js': Object.keys(namespace1).sort(), 'A.svelte': Object.keys(namespace2).sort(), 'B.svelte': Object.keys(namespace3).sort() });
/** The names among `names` that are properties of each instance exports object. */
export const properties = (names) => [a, a2, b].map((exports) => names.filter((name) => name in exports));
