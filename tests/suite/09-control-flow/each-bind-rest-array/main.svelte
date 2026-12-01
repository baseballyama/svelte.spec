<script>
	let items = $state([["a", "b"]]);
</script>

{#each items as [first, ...rest]}
	<input bind:value={rest[0]} />
{/each}
