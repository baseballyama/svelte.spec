<script>
	let selected = $state(['a']);
</script>

<select multiple bind:value={selected}>
	<option>a</option>
	<option>b</option>
</select>
<button onclick={() => (selected = 'b')}>b</button>
