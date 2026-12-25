import { mount, flushSync } from 'svelte';
import { item, log, show } from './log.js';
item('main.svelte.js', 'module', 0);
import Counter from './Counter.svelte';
item('main.svelte.js', 'module', 1);
import Reader from './Reader.svelte';
item('main.svelte.js', 'module', 2);
import { target } from './shared.svelte.js';
item('main.svelte.js', 'module', 3);
let a;
item('main.svelte.js', 'module', 4);
let b;
item('main.svelte.js', 'module', 5);
let r;
item('main.svelte.js', 'module', 6);
let v;
item('main.svelte.js', 'module', 7);
import { click } from './Counter.svelte';
import * as namespace0 from './shared.svelte.js';
import * as namespace1 from './Counter.svelte';
import * as namespace2 from './Reader.svelte';

const targets = [];
function create(component) {
	const target = document.body.appendChild(document.createElement('div'));
	targets.push(target);
	return mount(component, { target });
}
export const ops = [
	() => {
		const exports = create(Counter);
		flushSync();
		a = exports;
		flushSync();
	},
	() => {
		const exports = create(Counter);
		flushSync();
		b = exports;
		flushSync();
	},
	() => {
		const exports = create(Reader);
		flushSync();
		r = exports;
		flushSync();
	},
	() => {
		target.of = a;
	},
	() => {
		flushSync();
	},
	() => {
		log(a.n + ' ' + a.big.v + ' ' + a.plain + ' ' + a.double + ' ' + a.constant.k + ' ' + a.clicks + ' ' + a.tracked);
	},
	() => {
		v = a.add(2, 'q');
	},
	() => {
		log(v + ' ' + a.n + ' ' + a.plain + ' ' + a.double + ' ' + b.n + ' ' + b.plain);
	},
	() => {
		flushSync();
	},
	() => {
		b.add(5, '');
	},
	() => {
		flushSync();
	},
	() => {
		a.replace(9);
	},
	() => {
		flushSync();
	},
	() => {
		log(a.big.v + ' ' + b.big.v);
	},
	() => {
		log(a.add === b.add);
	},
	() => {
		log(a.constant === a.constant);
	},
	() => {
		click();
	},
	() => {
		log(a.clicks + ' ' + b.clicks + ' ' + a.tracked);
	},
	() => {
		flushSync();
	}
];
/** The texts of every instance. */
export const texts = () => targets.map((target) => [...target.querySelectorAll('p')].map((p) => p.textContent));
/** The names of the exports of the other modules. */
export const keys = () => ({ 'shared.svelte.js': Object.keys(namespace0).sort(), 'Counter.svelte': Object.keys(namespace1).sort(), 'Reader.svelte': Object.keys(namespace2).sort() });
/** The names among `names` that are properties of each instance exports object. */
export const properties = (names) => [a, b, r].map((exports) => names.filter((name) => name in exports));
