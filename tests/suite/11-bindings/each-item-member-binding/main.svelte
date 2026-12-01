<script>
	let items = $state([{ v: "" }]);
</script>

{#each items as item}
	<input bind:value={item.v} />
{/each}
