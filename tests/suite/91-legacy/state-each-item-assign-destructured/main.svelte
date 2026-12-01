<script>
	let items = [{ n: 1 }, { n: 2 }];
</script>

{#each items as { n }}
	<button on:click={() => (n = n * 10)}>{n}</button>
{/each}
<p>{items.map((i) => i.n).join(',')}</p>
