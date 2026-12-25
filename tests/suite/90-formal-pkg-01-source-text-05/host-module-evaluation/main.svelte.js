import { mount, flushSync } from 'svelte';
import { item, log, show } from './log.js';
item('main.svelte.js', 'module', 0);
import { n, up, twice } from './counter.svelte.js';
item('main.svelte.js', 'module', 1);
import name, { obj } from './left.svelte.js';
item('main.svelte.js', 'module', 2);
import * as right from './right.svelte.js';
item('main.svelte.js', 'module', 3);
let view;
item('main.svelte.js', 'module', 4);
log(n + ' ' + name + ' ' + right.label);
item('main.svelte.js', 'module', 5);
log(obj === right.obj);
import * as namespace0 from './counter.svelte.js';
import * as namespace1 from './left.svelte.js';
import * as namespace2 from './right.svelte.js';

const targets = [];
function create(component) {
	const target = document.body.appendChild(document.createElement('div'));
	targets.push(target);
	return mount(component, { target });
}
export const ops = [
	() => {
		up(4);
	},
	() => {
		log(n);
	},
	() => {
		view = twice();
	},
	() => {
		log(view);
	},
	() => import('./late.svelte.js'),
	() => {
		log(right.obj.v);
	},
	() => import('./late.svelte.js'),
	() => {
		log(obj.v);
	}
];
/** The texts of every instance. */
export const texts = () => targets.map((target) => [...target.querySelectorAll('p')].map((p) => p.textContent));
/** The names of the exports of the other modules. */
export const keys = () => ({ 'counter.svelte.js': Object.keys(namespace0).sort(), 'left.svelte.js': Object.keys(namespace1).sort(), 'right.svelte.js': Object.keys(namespace2).sort() });
/** The names among `names` that are properties of each instance exports object. */
export const properties = (names) => [].map((exports) => names.filter((name) => name in exports));
