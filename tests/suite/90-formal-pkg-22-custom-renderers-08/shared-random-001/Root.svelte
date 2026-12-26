<script>
	import C0 from './C0.svelte';
	import { state } from './state.svelte.js';
	import { see } from './shared.js';
	$effect(() => {
		state.version;
		see();
	});
</script>
{#each state.l as i (i)}{#if state.c}{#each state.k as j (j)}<u>{j}</u>{/each}{:else}r5{/if}{#each state.k as j (j)}y7{/each}{/each}<C0 />
