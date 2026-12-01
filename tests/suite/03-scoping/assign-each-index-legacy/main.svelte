<script>
	let items = [1];
</script>

{#each items as item, i}
	<button on:click={() => (i = 2)}>x</button>
{/each}
