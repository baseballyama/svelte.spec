<script>
	let opts = [{ label: 'a' }, { label: 'b' }];
	let selected = opts[0];
</script>

<select>
	{#each opts as o}<option value={o}>{o.label}</option>{/each}
</select>
<button on:click={() => (selected.label = 'X')}>m</button>
<button on:click={() => (opts = opts)}>r</button>
<p>{selected.label}</p>
