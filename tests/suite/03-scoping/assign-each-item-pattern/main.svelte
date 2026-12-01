<script>
	let items = $state([1]);
</script>

{#each items as item}
	<button onclick={() => ([item] = [2])}>x</button>
{/each}
