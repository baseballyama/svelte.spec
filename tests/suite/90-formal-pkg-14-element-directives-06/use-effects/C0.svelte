<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	let v1 = $state(1);
	let v2 = $state(1);
	function f0(el, arg) { host(el); log('act'); log('tracking', $effect.tracking()); $effect(() => { log('one', v0); return () => { log('one gone'); }; }); $effect(() => { log('outer', v1); $effect(() => { log('inner', v2); return () => { log('inner gone'); }; }); return () => { log('outer gone'); }; }); const made = { destroy() { method(this === made, arguments, 0); log('destroy'); } }; return made; }
	let shown = $state(true);
	const ops = [
		() => { v0 = 2; },
		() => { v2 = 2; },
		() => { v1 = 2; },
		() => { v1 = 3; v2 = 3; },
		() => { shown = false; },
		() => { v0 = 9; v1 = 9; v2 = 9; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}<p use:f0></p>{/if}
