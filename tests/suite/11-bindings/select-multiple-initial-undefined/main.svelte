<script>
	let selected = $state();
</script>

<select multiple bind:value={selected}>
	<option>a</option>
	<option selected>b</option>
	<option selected>c</option>
</select>
<output>{JSON.stringify(selected)}</output>
