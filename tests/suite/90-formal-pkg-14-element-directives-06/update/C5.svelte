<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	function f0(el, arg) { host(el); const made = { update(arg) { method(this === made, arguments, 1); log('update', arg); throw new Error('boom'); } }; return made; }
	function p0() { log('param', v0); return v0; }
	let shown = $state(true);
	const ops = [
		() => { v0 = 2; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()}></p>{/if}
