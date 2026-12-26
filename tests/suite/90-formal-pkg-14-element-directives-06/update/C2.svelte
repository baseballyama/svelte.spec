<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(0);
	function f0(el, arg) { host(el); $effect(() => { v1 = (v0 + 1); }); const made = { update(arg) { method(this === made, arguments, 1); log('update', arg); } }; return made; }
	function p0() { log('param', v1); return v1; }
	let shown = $state(true);
	const ops = [
		() => { v0 = 2; },
		() => { v1 = 9; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()}></p>{/if}
