<script>
	let picked = $state(['b']);
	let options = $state(['a', 'b', 'c']);
</script>

<select multiple bind:value={picked}>
	{#each options as o}
		<option>{o}</option>
	{/each}
</select>
<button onclick={() => picked.push('c')}>push</button>
<button onclick={() => (picked = [])}>empty</button>
<output>{JSON.stringify(picked)}</output>
