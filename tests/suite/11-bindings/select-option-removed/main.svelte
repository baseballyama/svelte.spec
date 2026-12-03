<script>
	let selected = $state();
	let items = $state(['a', 'b', 'c']);
</script>

<button onclick={() => (items = ['b', 'c'])}>remove a</button>
<p>selected: {selected}</p>
<select bind:value={selected}>
	{#each items as letter}
		<option>{letter}</option>
	{/each}
</select>
