<script>
	const options = [{ name: 'a' }, { name: 'b' }];
	let selected = $state(options[1]);
</script>

<select bind:value={selected}>
	{#each options as option}
		<option value={option}>{option.name}</option>
	{/each}
</select>
<output>{selected === options[0]} {selected === options[1]}</output>
