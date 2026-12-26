<script>
	import Child from './Child.svelte';
	let more = $state(false);
</script>

<Child />
{#each ['1', '2'] as x}<i>{x}</i><Child />{/each}
<button onclick={() => (more = more === false)}>more</button>
{#if more}<Child />{/if}
