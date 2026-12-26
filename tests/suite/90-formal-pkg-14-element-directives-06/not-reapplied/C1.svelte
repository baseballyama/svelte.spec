<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	const d0 = $derived((v0 % 2));
	function f0(el, arg) { host(el); log('a', arg); const made = { update(arg) { method(this === made, arguments, 1); log('a.update', arg); }, destroy() { method(this === made, arguments, 0); log('a.destroy'); } }; return made; }
	function p0() { log('param', d0); return d0; }
	let shown = $state(true);
	const ops = [
		() => { v0 = 3; },
		() => { v0 = 4; },
		() => { v0 = 6; },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()}></p>{/if}
