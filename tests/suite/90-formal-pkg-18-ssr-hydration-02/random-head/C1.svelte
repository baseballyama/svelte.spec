<svelte:options runes css="injected" />

<script>
	import { text } from './h.js';
	import C2 from './C2.svelte';

	let { a: v0 } = $props();
	let v1 = $state(v0);
</script>

<svelte:head><C2 a={text('c&d') + text(v0)} b={text(v1) + text('c&d')} />{#each ['p', 'q'] as v2}<meta /><meta content={'x<y'} />{/each}</svelte:head><span>{v1}</span>{@html '<s>h<\/s>'}{#if false}<u>{v1}</u>{/if}

<style>
	:global(p) {
		--c1: 1;
	}
</style>
