import { mount, flushSync } from 'svelte';
import { item, log, show } from './log.js';
item('main.svelte.js', 'module', 0);
import { box, bump } from './state.svelte.js';
item('main.svelte.js', 'module', 1);
import './watch.svelte.js';
item('main.svelte.js', 'module', 2);
log('main');
item('main.svelte.js', 'module', 3);
bump(10);
import * as namespace0 from './state.svelte.js';
import * as namespace1 from './watch.svelte.js';

const targets = [];
function create(component) {
	const target = document.body.appendChild(document.createElement('div'));
	targets.push(target);
	return mount(component, { target });
}
export const ops = [
	() => {
		bump(2);
	},
	() => {
		flushSync();
	},
	() => {
		bump(0);
	},
	() => {
		flushSync();
	},
	() => {
		box.in = { t: 'y' };
	},
	() => {
		flushSync();
	},
	() => {
		box.v = 5;
	},
	() => {
		flushSync();
	},
	() => import('./late.svelte.js'),
	() => {
		box.in.t = 'z';
	},
	() => {
		flushSync();
	}
];
/** The texts of every instance. */
export const texts = () => targets.map((target) => [...target.querySelectorAll('p')].map((p) => p.textContent));
/** The names of the exports of the other modules. */
export const keys = () => ({ 'state.svelte.js': Object.keys(namespace0).sort(), 'watch.svelte.js': Object.keys(namespace1).sort() });
/** The names among `names` that are properties of each instance exports object. */
export const properties = (names) => [].map((exports) => names.filter((name) => name in exports));
