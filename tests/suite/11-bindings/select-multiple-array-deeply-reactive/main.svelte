<script>
	let selected = $state([]);
</script>

<select multiple bind:value={selected}>
	<option value="a">a</option>
	<option value="b">b</option>
</select>
<button onclick={() => selected.push('b')}>push</button>
<output>{selected.join(', ')}</output>
