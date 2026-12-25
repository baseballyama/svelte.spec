import { mount, flushSync } from 'svelte';
import { item, log, show } from './log.js';
item('main.svelte.js', 'module', 0);
import Child from './Child.svelte';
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
const given = { x: 1, in: { y: 2 } };
item('main.svelte.js', 'module', 7);
let v;
import * as namespace0 from './shared.svelte.js';
import * as namespace1 from './Child.svelte';
import * as namespace2 from './Reader.svelte';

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
		a.state = given;
	},
	() => {
		flushSync();
	},
	() => {
		v = a.isDeep(given);
	},
	() => {
		log(v);
	},
	() => {
		a.state.in.y = 7;
	},
	() => {
		flushSync();
	},
	() => {
		log(given.in.y);
	},
	() => {
		b.set(given);
	},
	() => {
		flushSync();
	},
	() => {
		b.state = a.state;
	},
	() => {
		flushSync();
	},
	() => {
		v = a.get();
	},
	() => {
		log(v === b.state);
	},
	() => {
		b.state.x = 30;
	},
	() => {
		flushSync();
	},
	() => {
		a.raw = given;
	},
	() => {
		flushSync();
	},
	() => {
		v = a.isRaw(given);
	},
	() => {
		log(v);
	},
	() => {
		log(b.raw.x);
	},
	() => {
		a.fixed = given;
	},
	() => {
		a.flat = 4;
	},
	() => {
		flushSync();
	},
	() => {
		a.fixed.x += 1;
	},
	() => {
		flushSync();
	},
	() => {
		log(given.x + ' ' + a.fixed.x + ' ' + a.flat + ' ' + b.fixed.x);
	}
];
/** The texts of every instance. */
export const texts = () => targets.map((target) => [...target.querySelectorAll('p')].map((p) => p.textContent));
/** The names of the exports of the other modules. */
export const keys = () => ({ 'shared.svelte.js': Object.keys(namespace0).sort(), 'Child.svelte': Object.keys(namespace1).sort(), 'Reader.svelte': Object.keys(namespace2).sort() });
/** The names among `names` that are properties of each instance exports object. */
export const properties = (names) => [a, b, r].map((exports) => names.filter((name) => name in exports));
