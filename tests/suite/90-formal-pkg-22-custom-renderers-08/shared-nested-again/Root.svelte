<svelte:options customRenderer="./a.js" />
<script>
	import First from './First.svelte';
	import One from './One.svelte';
	import { state } from './state.svelte.js';
	import { see } from './shared.js';
	$effect(() => {
		state.version;
		see();
	});
</script>
{#if state.b}<First />{/if}{#each state.l as i (i)}<One {i} />{/each}
