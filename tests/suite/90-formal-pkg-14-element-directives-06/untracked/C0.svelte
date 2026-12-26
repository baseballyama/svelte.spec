<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state({ a: 1 });
	let v2 = $state.raw({ act: f0 });
	const d0 = $derived((v0 + 10));
	function f0(el, arg) { host(el); log('act', arg, v0, v1.a, d0); log('tracking', $effect.tracking()); const made = { destroy() { method(this === made, arguments, 0); log('destroy'); } }; return made; }
	function p0() { log('param', (v0 + v1.a)); return (v0 + v1.a); }
	let shown = $state(true);
	const ops = [
		() => { v0 = 2; },
		() => { v1.a = 5; },
		() => { v2 = { act: undefined }; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:v2.act={p0()}></p>{/if}
