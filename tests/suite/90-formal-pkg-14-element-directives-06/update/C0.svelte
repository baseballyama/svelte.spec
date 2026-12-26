<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(true);
	let v1 = $state({ x: 1, y: 1 });
	let v2 = $state(5);
	function f0(el, arg) { host(el); log('a', arg); const made = { update(arg) { method(this === made, arguments, 1); log('a.update', arg); }, destroy() { method(this === made, arguments, 0); log('a.destroy'); } }; return made; }
	function p0() { log('param', (v0 ? v1.x : v2)); return (v0 ? v1.x : v2); }
	let shown = $state(true);
	const ops = [
		() => { v2 = 6; },
		() => { v1.y = 2; },
		() => { v1.x = 2; },
		() => { v0 = false; },
		() => { v1.x = 3; },
		() => { v2 = 7; },
		() => { v2 = 7; },
		() => { v2 = 8; v2 = 7; },
		() => { v2 = 8; v2 = 9; v0 = true; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()}></p>{/if}
