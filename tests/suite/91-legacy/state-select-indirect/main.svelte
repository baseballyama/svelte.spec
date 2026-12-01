<script>
	let selected;
	let opts = [{ label: 'a' }, { label: 'b' }];
</script>

<select bind:value={selected}>
	{#each opts as o}<option value={o}>{o.label}</option>{/each}
</select>
<button on:click={() => (selected.label = 'X')}>m</button>
<button on:click={() => (opts = opts)}>r</button>
