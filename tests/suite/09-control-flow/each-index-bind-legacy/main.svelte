<script>
	let items = ['a'];
</script>

{#each items as item, i}<input bind:value={i} />{/each}
