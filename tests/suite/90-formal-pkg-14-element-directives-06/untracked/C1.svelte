<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state({ a: 1 });
	function f0(el, arg) { host(el); log('act', arg); log('reads', v1, v2.a); const made = { update(arg) { method(this === made, arguments, 1); log('act.update', arg); }, destroy() { method(this === made, arguments, 0); log('act.destroy'); } }; return made; }
	function p0() { log('param', v0); return v0; }
	let shown = $state(true);
	const ops = [
		() => { v1 = 2; },
		() => { v2.a = 2; },
		() => { v0 = 2; },
		() => { v1 = 3; v2.a = 3; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()}></p>{/if}
