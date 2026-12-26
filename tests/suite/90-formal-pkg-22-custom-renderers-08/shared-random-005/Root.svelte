<svelte:options customRenderer="./z.js" />
<script>
	import C0 from './C0.svelte';
	import C2 from './C2.svelte';
	import { state } from './state.svelte.js';
	import { see } from './shared.js';
	$effect(() => {
		state.version;
		see();
	});
</script>
{#each state.l as i (i)}<C0 {i} />{i}{/each}<C2 />
