<script>
	let items = [{}];
</script>

{#each items as { n = 5 }}<button on:click={() => { n += 1; n += 1; }}>{n}</button>{/each}
