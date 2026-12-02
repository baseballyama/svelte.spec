<script>
	let items = $state([{ id: 1, el: null }]);
</script>

{#each items as { id, el } (id)}
	<div bind:this={el}></div>
{/each}
