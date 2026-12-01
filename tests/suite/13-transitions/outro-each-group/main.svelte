<script>
	let items = $state([1, 2, 3, 4, 5]);

	function t(node, duration) {
		return { duration };
	}
</script>

<button onclick={() => (items = [5])}>remove</button>

{#each items as item (item)}
	{#if item === 3}
		<p>{item}</p>
	{:else}
		<p out:t|global={item === 2 ? 0 : item === 1 ? 100 : 200}>{item}</p>
	{/if}
{/each}
