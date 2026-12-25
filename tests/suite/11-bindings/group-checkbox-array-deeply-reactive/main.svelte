<script>
	let selected = $state([]);
</script>

<input type="checkbox" value="a" bind:group={selected} />
<button onclick={() => selected.push('b')}>push</button>
<output>{selected.join(', ')}</output>
