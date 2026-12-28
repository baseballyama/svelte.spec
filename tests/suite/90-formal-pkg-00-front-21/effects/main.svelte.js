import { log } from './log.js';
import { untrack, flushSync } from 'svelte';
let n = $state(0), m = $state(0), on = $state(true);
log($effect.tracking());
const stop = $effect.root(() => {
	$effect(() => { log('effect', n, $effect.tracking(), untrack(() => m)); return () => { log('teardown', n); }; });
	$effect.pre(() => { log('pre', n); });
	$effect(() => { if (on) { $effect(() => { log('nested', m); return () => log('nested teardown'); }); } });
	return () => log('root teardown');
});
export function add() { n += 1; n += 1; log('added'); }
export function inner() { m++; }
export function off() { on = false; flushSync(); log('flushed'); }
export function end() { stop(); n = 100; }
export function orphan() { $effect(() => {}); }
