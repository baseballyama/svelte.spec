<script>
	let picked = $state([]);
</script>

<input type="checkbox" bind:group={picked} value={NaN} />
<input type="checkbox" bind:group={picked} value={NaN} />
<input type="checkbox" bind:group={picked} value={0} />
<input type="checkbox" bind:group={picked} value={-0} />
<output>{picked.length} {picked.map(String).join(',')}</output>
