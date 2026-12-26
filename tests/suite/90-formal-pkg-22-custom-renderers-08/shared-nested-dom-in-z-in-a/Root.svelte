<svelte:options customRenderer="./a.js" />
<script>
	import One from './One.svelte';
	import { state } from './state.svelte.js';
	import { see } from './shared.js';
	$effect(() => {
		state.version;
		see();
	});
</script>
{#each state.l as i (i)}<One {i} />{/each}
