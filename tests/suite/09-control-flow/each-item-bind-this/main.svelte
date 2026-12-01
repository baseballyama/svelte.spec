<script>
	let items = $state([{ id: 1, element: null }]);
</script>

{#each items as { id, element } (id)}<div bind:this={element}></div>{/each}
