<script>
	const list = $state([3, 1, 2]);
	const operations = {
		push: () => list.push(4),
		pop: () => list.pop(),
		shift: () => list.shift(),
		unshift: () => list.unshift(9),
		splice: () => list.splice(1, 1, 5, 6),
		sort: () => list.sort((a, b) => a - b),
		reverse: () => list.reverse(),
		fill: () => list.fill(0, 0, 1),
		copyWithin: () => list.copyWithin(1, 0, 1)
	};
</script>

{#each Object.entries(operations) as [name, fn]}
	<button onclick={fn}>{name}</button>
{/each}
<p>{#each list as item}{item};{/each}</p>
