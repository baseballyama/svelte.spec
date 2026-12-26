<svelte:options customRenderer="./z.js" />
<script>
	import C1 from './C1.svelte';
	import { state } from './state.svelte.js';
</script>
y2<C1 /><div>{state.s}{#each state.l as i (i)}{#if state.b}l7{i}{i}{/if}{i}{i}{/each}</div>{state.s}
