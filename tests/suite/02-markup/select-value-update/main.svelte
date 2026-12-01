<script>
	let value = $state('a');
	let items = $state(['a', 'b']);
</script>

<button onclick={() => (value = 'c')}>v</button>
<button onclick={() => items.push('c')}>o</button>
<select {value}>{#each items as item}<option>{item}</option>{/each}</select>
