<script>
	let rows = [{ n: 1, xs: [1, 2] }, { n: 2, xs: [3] }];
</script>

{#each rows as row}<button on:click={() => (row.n += 10)}>a</button><p>{row.n}</p>{#each row.xs as x}<button on:click={() => (x = 0)}>b</button><p>{x}</p>{/each}{/each}
<p>{rows[1].xs[0] + rows[0].n}</p>
