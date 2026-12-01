<script>
	let items = [{ n: 'a' }];
	$: shown = items;
</script>

{#each shown as item}<input bind:value={item.n} />{/each}
<p>{items[0].n}</p>
