<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	function f0(el, arg) { host(el); $effect(() => { log('act', v1); return () => { log('act gone'); }; }); const made = { update(arg) { method(this === made, arguments, 1); log('update', arg); log('tracking', $effect.tracking()); $effect(() => { log('update', v1); return () => { log('update gone'); }; }); }, destroy() { method(this === made, arguments, 0); log('destroy'); } }; return made; }
	function p0() { log('param', v0); return v0; }
	function p1() { return 1; }
	let shown = $state(true);
	const ops = [
		() => { v1 = 2; },
		() => { v0 = 2; },
		() => { v1 = 3; },
		() => { v0 = 3; },
		() => { shown = false; },
		() => { v1 = 9; v0 = 9; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()} use:f0={p1()}></p>{/if}
