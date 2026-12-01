<script>
	let items = [{ n: 1 }, { n: 2 }];
	$: total = items.reduce((a, b) => a + b.n, 0);
</script>

{#each items as item}
	<button on:click={() => item.n++}>{item.n}</button>
{/each}
<p>{total}</p>
