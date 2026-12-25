import { mount, flushSync } from 'svelte';
import { item, log, show } from './log.js';
item('main.svelte.js', 'module', 0);
import * as all from './All.svelte';
item('main.svelte.js', 'module', 1);
import * as plain from './Plain.svelte';
item('main.svelte.js', 'module', 2);
import All, { count, increment as inc, Other } from './All.svelte';
item('main.svelte.js', 'module', 3);
import { fromAll } from './lib.js';
item('main.svelte.js', 'module', 4);
let a;
item('main.svelte.js', 'module', 5);
let b;
item('main.svelte.js', 'module', 6);
log(all.count + ' ' + all.total + ' ' + all.renamed + ' ' + all.viaImport + ' ' + all.fromLib + ' ' + all.starred + ' ' + all.lib.starred);
item('main.svelte.js', 'module', 7);
log(all.nothing);
item('main.svelte.js', 'module', 8);
log(all.default === All);
item('main.svelte.js', 'module', 9);
log(all.Other === plain.default);
item('main.svelte.js', 'module', 10);
log(Other === All);
import * as namespace0 from './All.svelte';
import * as namespace1 from './Plain.svelte';
import * as namespace2 from './lib.js';
import * as namespace3 from './star.js';

const targets = [];
function create(component) {
	const target = document.body.appendChild(document.createElement('div'));
	targets.push(target);
	return mount(component, { target });
}
export const ops = [
	() => {
		const exports = create(All);
		flushSync();
		a = exports;
		flushSync();
	},
	() => {
		const exports = create(All);
		flushSync();
		b = exports;
		flushSync();
	},
	() => {
		inc(5);
	},
	() => {
		log(count + ' ' + all.count + ' ' + fromAll + ' ' + all.renamed);
	},
	() => {
		all.bumpLib();
	},
	() => {
		log(all.fromLib + ' ' + all.viaImport + ' ' + all.lost);
	},
	() => {
		log(a.hidden + ' ' + a.total + ' ' + a.count + ' ' + a.increment + ' ' + b.renamed);
	},
	() => {
		log(a === b);
	}
];
/** The texts of every instance. */
export const texts = () => targets.map((target) => [...target.querySelectorAll('p')].map((p) => p.textContent));
/** The names of the exports of the other modules. */
export const keys = () => ({ 'All.svelte': Object.keys(namespace0).sort(), 'Plain.svelte': Object.keys(namespace1).sort(), 'lib.js': Object.keys(namespace2).sort(), 'star.js': Object.keys(namespace3).sort() });
/** The names among `names` that are properties of each instance exports object. */
export const properties = (names) => [a, b].map((exports) => names.filter((name) => name in exports));
