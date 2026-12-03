<script>
	let value = $state('a');
	let items = $state(['a', 'b']);
	let fixed = $state(['a', 'b']);
	const wanted = 'c';
</script>

<button onclick={() => (value = 'b')}>b</button>
<button onclick={() => (value = 'c')}>c</button>
<button onclick={() => items.push('c')}>o</button>
<button onclick={() => fixed.push('c')}>f</button>
<button onclick={() => fixed.pop()}>r</button>
<select {value}>{#each items as item}<option>{item}</option>{/each}</select>
<select value={wanted}>{#each fixed as item (item)}<option>{item}</option>{/each}</select>
