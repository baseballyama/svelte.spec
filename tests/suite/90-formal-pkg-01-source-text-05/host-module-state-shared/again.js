import { item, log, show } from './log.js';
item('again.js', 'module', 0);
import * as ns from './store.svelte.js';
item('again.js', 'module', 1);
export { store as again } from './store.svelte.js';
item('again.js', 'module', 2);
export const other = { link: ns.store };
