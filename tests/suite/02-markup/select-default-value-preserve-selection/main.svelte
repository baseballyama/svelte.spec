<script>
	let defaultValue = $state('b');
	let late = $state([]);
	let options = $state(['a', 'b', 'c']);
</script>

<select value={null} {defaultValue}>
	<option value="a">A</option>
	<option value="b">B</option>
</select>

<select defaultValue="b">
	{#each late as option}<option value={option}>{option}</option>{/each}
</select>

<select {defaultValue}>
	{#each options as option}<option value={option}>{option}</option>{/each}
</select>

<button onclick={() => (defaultValue = 'a')}>change default</button>
<button onclick={() => (late = ['a', 'b', 'c'])}>load options</button>
<button onclick={() => options.push('d')}>add option</button>
