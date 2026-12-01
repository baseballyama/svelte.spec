<script>
	let selected = $state('none');
</script>

<select bind:value={selected}>
	<option disabled>a</option>
	<option>b</option>
	<option>c</option>
</select>
<output>{selected}</output>
