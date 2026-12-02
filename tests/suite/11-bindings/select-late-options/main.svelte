<script>
	let { items = [], selected = 'two' } = $props();
	let list = $state(items);
</script>

<select bind:value={selected}>
	{#each list as item}
		<option>{item}</option>
	{/each}
</select>
<button onclick={() => (list = ['one', 'two', 'three'])}>load</button>
<p>selected: {selected || 'nothing'}</p>
