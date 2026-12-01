<script>
	let selected = $state(['b', 'c']);
</script>

<select multiple bind:value={selected}>
	<option>a</option>
	<option>b</option>
	<option>c</option>
</select>
<button onclick={() => (selected = ['a'])}>a</button>
<button onclick={() => (selected = undefined)}>undefined</button>
<output>{JSON.stringify(selected)}</output>
