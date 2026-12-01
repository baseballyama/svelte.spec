<script>
	let items = ["a"];
</script>

{#each items as item}
	<button on:click={() => (item = "b")}>{item}</button>
	<input bind:value={item} />
{/each}
