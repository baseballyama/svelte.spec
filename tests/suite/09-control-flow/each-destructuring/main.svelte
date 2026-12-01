<script>
	let items = $state([{ id: 1, name: 'a', extra: 1, more: 2 }, { id: 2, extra: 3 }]);
	let pairs = [[1, 2, 3], [4]];
</script>

<button onclick={() => (items[1].name = 'b')}>name</button>
<p>{#each items as { id, name = 'anon', ...rest }, i (id)}[{i}:{id}:{name}:{Object.keys(rest).join(',')}]{/each}</p>
<p>{#each pairs as [first, second = 'none', ...others]}[{first}:{second}:{others.length}]{/each}</p>
