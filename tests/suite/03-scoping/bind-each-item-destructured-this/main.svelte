<script>
	let array = $state([{ id: 1, element: null }]);
</script>

{#each array as { id, element } (id)}
	<input bind:this={element} />
{/each}
