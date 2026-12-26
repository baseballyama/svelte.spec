<svelte:options runes={true} />
<script>
	import { untrack } from 'svelte';
	import { log, handled, host, method } from './lib.js';
	let v0 = $state(1);
	function f0(el, arg) { host(el); $effect(() => { log('effect', v0); v0 = v0; return () => { log('gone'); }; }); const made = { destroy() { method(this === made, arguments, 0); log('destroy'); } }; return made; }
	function f1(el, arg) { host(el); $effect(() => { log('bad', v0); throw new Error('boom'); }); }
	let shown = $state(true);
	const ops = [
		() => { v0 = 2; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:boundary onerror={handled}>
	{#if shown}<p use:f0 use:f1></p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
