<script>
	let selected = $state();
</script>

<select multiple bind:value={selected}>
	<option>a</option>
	<option>b</option>
</select>
<output>{String(selected)}</output>
