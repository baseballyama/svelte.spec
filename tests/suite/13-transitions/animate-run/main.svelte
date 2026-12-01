<script>
	let items = $state([1, 2, 3]);

	function move(node, { from, to }, params) {
		console.log(`${node.id} ${from.top}->${to.top} ${params}`);
		return {
			duration: 100,
			css: (t, u) => `margin-top: ${u * (from.top - to.top)}px`,
			tick: (t) => {
				if (node.id === 'i1') console.log(`tick ${t}`);
			}
		};
	}

	/** @param {string} type */
	const log = (type) => () => console.log(type);
</script>

<button onclick={() => items.reverse()}>reverse</button>

<ul>
	{#each items as item (item)}
		<li id="i{item}" animate:move onintrostart={log('introstart')} onintroend={log('introend')}>{item}</li>
	{/each}
</ul>
