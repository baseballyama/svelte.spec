<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ x: 1, y: 1 });
	let v3 = $state(1);
	const d0 = $derived((v1 % 2));
	function f0(el, arg) { host(el); const made = { update(arg) { method(this === made, arguments, 1); log('update', (v3 ? v2.x : v2.y), d0); untrack(() => { log('quiet', v1); }); $effect(() => { log('effect', v2.y); }); } }; return made; }
	function p0() { log('param', v0); return { a: 1 }; }
	let shown = $state(true);
	const ops = [
		() => { v0 = 2; },
		() => { v1 = 3; },
		() => { v1 = 4; },
		() => { v2.y = 2; },
		() => { v2.x = 2; },
		() => { v3 = 0; },
		() => { v2.x = 3; },
		() => { v2.y = 3; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()}></p>{/if}
