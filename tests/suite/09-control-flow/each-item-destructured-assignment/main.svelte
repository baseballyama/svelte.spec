<script>
	let items = $state([{ name: "a" }]);
</script>

{#each items as { name }}
	<button onclick={() => (name = "b")}>{name}</button>
{/each}
