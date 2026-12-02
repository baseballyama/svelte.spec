<script>
	let v = $state('b');
</script>

<select bind:value={v}>
	<option>a</option>
	<option>b</option>
</select>
<button onclick={() => (v = undefined)}>undefined</button>
<output>{String(v)}</output>
