<script>
	let items = $state([{ name: "a" }]);
</script>

{#each items as item, i}
	<button onclick={() => (i = 0)}>{item.name}</button>
{/each}
