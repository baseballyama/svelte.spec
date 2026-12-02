<script>
	const resolvers = {};
	let items = $state(['a', 'b']);
	const promises = {};
	function get(id) {
		return (promises[id] ??= new Promise((r) => (resolvers[id] = r)));
	}
</script>

<button onclick={() => resolvers.b('B')}>resolve b</button>
<button onclick={() => items.unshift('c')}>add c</button>
<button onclick={() => resolvers.a('A')}>resolve a</button>
<p>{#each items as item (item)}{#await get(item)}<i>{item}…</i>{:then v}<b>{v}</b>{/await}{/each}</p>
