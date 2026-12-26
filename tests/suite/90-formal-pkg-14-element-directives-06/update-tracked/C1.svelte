<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	const d0 = $derived((v0 % 4));
	const d1 = $derived((d0 % 2));
	function f0(el, arg) { host(el); const made = { update(arg) { method(this === made, arguments, 1); log('update', d1); } }; return made; }
	function p0() { log('param'); return { a: 1 }; }
	let shown = $state(true);
	const ops = [
		() => { v0 = 2; },
		() => { v0 = 4; },
		() => { v0 = 5; },
		() => { v0 = 6; v0 = 5; },
		() => { v0 = 7; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()}></p>{/if}
