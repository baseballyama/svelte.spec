<script>
	const k = { id: 'outer' };
	let list = $state([{ id: 'a' }, { id: 'b' }, { id: 'c' }]);
</script>

<button onclick={() => (list = [list[2], list[0], list[1]])}>rotate</button>
<ul>
	{#each list as k (k.id)}
		<li>{k.id}</li>
	{/each}
</ul>
