<svelte:options runes={false} />

<script>
	let items = [[0, 'foo'], [1, 'bar'], [2, 'baz']];
	let first = '';
	let second = '';
	function tap(node, callback) {
		const handler = () => callback();
		node.addEventListener('click', handler);
		return { destroy: () => node.removeEventListener('click', handler) };
	}
</script>

{#each items as [item0, item1]}
	<button use:tap={() => ((first = item0), (second = item1))}>{item0}: {item1}</button>
{/each}
<p>first: {first}</p>
<p>second: {second}</p>
