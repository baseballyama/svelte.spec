import { mount, flushSync } from 'svelte';
import { item, log, show } from './log.js';
item('main.svelte.js', 'module', 0);
import First from './Counter.svelte';
item('main.svelte.js', 'module', 1);
import Second from './second.js';
item('main.svelte.js', 'module', 2);
import { default as Third, total } from './third.svelte.js';
item('main.svelte.js', 'module', 3);
let a;
item('main.svelte.js', 'module', 4);
let b;
item('main.svelte.js', 'module', 5);
let c;
item('main.svelte.js', 'module', 6);
let d;
item('main.svelte.js', 'module', 7);
log(First === Second);
item('main.svelte.js', 'module', 8);
log(Second === Third);
import * as namespace0 from './Counter.svelte';
import * as namespace1 from './second.js';
import * as namespace2 from './third.svelte.js';

const targets = [];
function create(component) {
	const target = document.body.appendChild(document.createElement('div'));
	targets.push(target);
	return mount(component, { target });
}
export const ops = [
	() => {
		const exports = create(First);
		flushSync();
		a = exports;
		flushSync();
	},
	() => {
		const exports = create(Second);
		flushSync();
		b = exports;
		flushSync();
	},
	() => {
		const exports = create(Third);
		flushSync();
		c = exports;
		flushSync();
	},
	() => {
		log(a.id + ' ' + b.id + ' ' + c.id + ' ' + a.created + ' ' + total.n);
	},
	() => {
		b.own = 7;
	},
	() => {
		flushSync();
	},
	() => import('./Counter.svelte'),
	() => {
		const exports = create(First);
		flushSync();
		d = exports;
		flushSync();
	},
	() => {
		log(a.own + ' ' + b.own + ' ' + d.own);
	}
];
/** The texts of every instance. */
export const texts = () => targets.map((target) => [...target.querySelectorAll('p')].map((p) => p.textContent));
/** The names of the exports of the other modules. */
export const keys = () => ({ 'Counter.svelte': Object.keys(namespace0).sort(), 'second.js': Object.keys(namespace1).sort(), 'third.svelte.js': Object.keys(namespace2).sort() });
/** The names among `names` that are properties of each instance exports object. */
export const properties = (names) => [a, b, c, d].map((exports) => names.filter((name) => name in exports));
