<script>
	let items = $state([{ name: "a" }]);
</script>

{#each items as { name, ...rest }}
	<input bind:value={rest.other} />
{/each}
