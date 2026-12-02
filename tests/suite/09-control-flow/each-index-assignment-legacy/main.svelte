<script>
	let items = ['a'];
</script>

{#each items as item, i}<button on:click={() => (i = 0)}>{item}</button>{/each}
