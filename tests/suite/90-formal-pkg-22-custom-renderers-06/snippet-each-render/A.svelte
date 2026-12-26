<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import EnterA from './EnterA.svelte';
	import { state } from './state.svelte.js';
	let { s } = $props();
	enter("component A");
</script>
{#snippet own()}<EnterA what="snippet own of A" /><own></own>{/snippet}{#each Array(2)}{@render s?.()}{@render own?.()}{/each}<box>{@render s?.()}</box>{#if state.later}{@render s?.()}{/if}
