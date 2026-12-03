<script>
	let value = $state('a');
</script>

<select bind:value>
	<option>a</option>
	<option>b</option>
	<option>c</option>
</select>
<button onclick={() => (value = 'c')}>c</button>
<output>{value}</output>
