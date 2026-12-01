<script>
	let items = $state([{ name: "a" }]);
</script>

{#each items as item}
	<button onclick={() => (item.name = "b")}>{item.name}</button>
	<input bind:value={item.name} />
{/each}
