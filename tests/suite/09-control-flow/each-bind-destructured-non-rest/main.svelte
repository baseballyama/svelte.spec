<script>
	let items = $state([{ inner: { v: "a" } }]);
</script>

{#each items as { inner }}
	<input bind:value={inner.v} />
{/each}
