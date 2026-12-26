<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state({ n: 0 });
	let v1 = $state({ to: undefined, k: 1 });
	function f0(el, arg) { host(el); const made = { update(arg) { method(this === made, arguments, 1); log('update'); } }; return made; }
	function p0() { log('param'); return v1; }
	let shown = $state(true);
	const ops = [
		() => { v1.to = v1; },
		() => { v1.k = 2; },
		() => { v0.n = 1; },
		() => { v1.other = v0; },
		() => { v0.n = 2; },
		() => { delete v1.other; },
		() => { v0.n = 3; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0={p0()}></p>{/if}
