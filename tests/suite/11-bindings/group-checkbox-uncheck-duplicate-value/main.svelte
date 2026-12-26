<script>
	let sel = $state([]);
</script>

<input type="checkbox" bind:group={sel} value="a" />
<input type="checkbox" bind:group={sel} value="a" />
<input type="checkbox" bind:group={sel} value="b" />
<p>{JSON.stringify(sel)}</p>
