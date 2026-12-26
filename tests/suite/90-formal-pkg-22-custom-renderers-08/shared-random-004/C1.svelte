<svelte:options customRenderer="./z.js" />
<script>
	import { state } from './state.svelte.js';
</script>
i3{#each state.l as i (i)}{#each state.k as j (j)}{state.s}{j}{i}{/each}<div>{i}</div>{#if state.c}{i}d1{i}{/if}{/each}
