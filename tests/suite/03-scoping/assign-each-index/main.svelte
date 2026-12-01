<script>
	let items = $state([1]);
</script>

{#each items as item, i}
	<button onclick={() => (i = 2)}>x</button>
{/each}
