import { mount, flushSync } from 'svelte';
import { item, log, show } from './log.js';
item('main.svelte.js', 'module', 0);
import * as c from './C.svelte';
item('main.svelte.js', 'module', 1);
import * as x from './x.svelte.js';
item('main.svelte.js', 'module', 2);
import * as y from './y.js';
item('main.svelte.js', 'module', 3);
log(c.one + ' ' + c.both + ' ' + c.two + ' ' + c.shared);
item('main.svelte.js', 'module', 4);
log(x.one + ' ' + x.shared + ' ' + y.shared + ' ' + y.two);
item('main.svelte.js', 'module', 5);
log(c.default === x.C);
import * as namespace0 from './C.svelte';
import * as namespace1 from './x.svelte.js';
import * as namespace2 from './y.js';
import * as namespace3 from './z.js';

const targets = [];
function create(component) {
	const target = document.body.appendChild(document.createElement('div'));
	targets.push(target);
	return mount(component, { target });
}
export const ops = [

];
/** The texts of every instance. */
export const texts = () => targets.map((target) => [...target.querySelectorAll('p')].map((p) => p.textContent));
/** The names of the exports of the other modules. */
export const keys = () => ({ 'C.svelte': Object.keys(namespace0).sort(), 'x.svelte.js': Object.keys(namespace1).sort(), 'y.js': Object.keys(namespace2).sort(), 'z.js': Object.keys(namespace3).sort() });
/** The names among `names` that are properties of each instance exports object. */
export const properties = (names) => [].map((exports) => names.filter((name) => name in exports));
