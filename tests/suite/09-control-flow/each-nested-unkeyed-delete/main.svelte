<script>
	let entries = $state([
		{ id: 'a', subitems: ['a'] },
		{ id: 'b', subitems: ['b'] },
		{ id: 'c', subitems: ['c'] }
	]);
</script>

<ul>{#each entries as entry}<li><button onclick={() => (entries = entries.filter((e) => e.id !== entry.id))}>delete</button>{entry.id}:{#each entry.subitems as s}{s}{/each}</li>{/each}</ul>
