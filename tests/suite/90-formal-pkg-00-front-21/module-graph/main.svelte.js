import { log } from './log.js';
import make, { state, bump as up, self as me } from './a.svelte.js';
import * as a from './a.svelte.js';
import Klass, { 'odd name' as odd } from './b.svelte.js';
export * from './b.svelte.js';
export * as ns from './a.svelte.js';
import json from 'data:application/json,{"j":[1]}' with { type: 'json' };
export { default as Same, value as other } from './b.svelte.js';
export default (log('default'), class { m() { return 'm'; } });
log('main', make(), state, a.plain, odd, new Klass().k, me === a.self, Klass.name, json);
$effect.root(() => { $effect(() => { log('effect', state.n, a.state.n); }); });
export function bump() { up(); log(a.plain, state.n, Object.keys(a)); }
export async function load() { const m = await import('./late.svelte.js'); log(m.default, m.x, (await import('./late.svelte.js')).x); }
