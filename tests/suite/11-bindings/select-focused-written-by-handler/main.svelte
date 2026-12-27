<script>
	let v = $state('a');
</script>

<select bind:value={v} onchange={() => (v = 'a')}>
	<option>a</option>
	<option>b</option>
</select>
<output>{v}</output>
