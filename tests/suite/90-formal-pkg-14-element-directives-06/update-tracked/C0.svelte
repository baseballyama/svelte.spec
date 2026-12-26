<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ x: 1 });
	function f0(el, arg) { host(el); const made = { update(arg) { method(this === made, arguments, 1); log('update', v1, v2.x); } }; return made; }
	function p0() { log('object', v0); return { a: 1 }; }
	function p1() { log('primitive', v0); return v0; }
	let shown = $state(true);
	const ops = [
		() => { v1 = 2; },
		() => { v0 = 2; },
		() => { v1 = 3; },
		() => { v1 = 4; },
		() => { v2.x = 2; },
		() => { v0 = 3; },
		() => { v2.x = 3; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()} use:f0={p1()}></p>{/if}
