<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	function f0(el, arg) { host(el); log('a', arg); $effect(() => { log('child'); return () => { log('child gone'); }; }); const made = { update(arg) { method(this === made, arguments, 1); log('update', arg); throw new Error('boom'); }, destroy() { method(this === made, arguments, 0); log('destroy'); } }; return made; }
	function p0() { log('param', v0); return v0; }
	let shown = $state(true);
	const ops = [
		() => { v0 = 2; },
		() => { v0 = 3; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:boundary onerror={handled}>
	{#if shown}<p use:f0={p0()}></p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
