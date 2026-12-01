<script>
	const a = { name: 'a' };
	const b = { name: 'b' };
	let items = $state.raw([a, b]);
</script>

<button onclick={() => (items = [b, a, { name: 'a' }])}>update</button>
<output>{#each items as item (item)}<span>{item.name}</span>{/each}</output>
