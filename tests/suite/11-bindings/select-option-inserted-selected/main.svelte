<script>
	let options = $state([1, 2, 3]);
	let selected = $state(2);
</script>

<button onclick={() => options.push(options.length + 1)}>add option</button>
<p>selected: {selected}</p>
<select bind:value={selected}>
	{#each options as o}
		<option selected={o === 4}>{o}</option>
	{/each}
</select>
