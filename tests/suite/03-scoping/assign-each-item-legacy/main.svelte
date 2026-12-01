<script>
	let items = ['a'];
</script>

{#each items as item}
	<button on:click={() => (item = 'b')}>x</button>
	<input bind:value={item} />
{/each}
