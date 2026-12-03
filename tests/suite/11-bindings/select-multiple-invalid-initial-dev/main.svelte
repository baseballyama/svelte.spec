<script>
	let selected = $state('c');
</script>

<select multiple bind:value={selected}>
	<option selected>a</option>
	<option>b</option>
</select>
<output>{selected}</output>
