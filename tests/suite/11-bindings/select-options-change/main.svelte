<script>
	let options = $state(['a', 'b']);
	let selected = $state('c');
</script>

<select bind:value={selected}>
	{#each options as option}
		<option>{option}</option>
	{/each}
</select>
<button onclick={() => options.push('c')}>add</button>
<output>{selected}</output>
