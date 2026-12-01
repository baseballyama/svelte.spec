<script>
	let items = [{ n: 'a' }];
	let shown;
	$: shown = items;
</script>

{#each shown as item}<input bind:value={item.n} />{/each}
<p>{items[0].n}</p>
