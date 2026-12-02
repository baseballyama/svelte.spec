<script>
	import Child from './Child.svelte';

	let show = $state(true);
	let items = $state(['a', 'b']);
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	{#each items as item (item)}
		<Child value={item} />
	{/each}
{/if}
