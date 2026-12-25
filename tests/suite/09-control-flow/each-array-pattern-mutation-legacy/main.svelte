<script>
	let items = [[1], [2]];
</script>

<button onclick={() => (items[0][0] = 7)}>mutate</button>
<p>{#each items as [value]}<i>{value}</i>{/each}</p>
<p>{#each items as { 0: value }}<i>{value}</i>{/each}</p>
