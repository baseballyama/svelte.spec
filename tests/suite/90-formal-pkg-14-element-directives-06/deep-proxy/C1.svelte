<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state([1, 2, { x: 1 }]);
	function f0(el, arg) { host(el); const made = { update(arg) { method(this === made, arguments, 1); log('update'); } }; return made; }
	function p0() { log('param'); return v0; }
	let shown = $state(true);
	const ops = [
		() => { v0.push(4); },
		() => { v0[2].x = 2; },
		() => { v0[5] = 1; },
		() => { v0.reverse(); },
		() => { v0.pop(); },
		() => { v0.length = 2; },
		() => { v0.length = 2; },
		() => { v0[0] = 3; v0[0] = 1; },
		() => { v0.splice(0, 1); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()}></p>{/if}
