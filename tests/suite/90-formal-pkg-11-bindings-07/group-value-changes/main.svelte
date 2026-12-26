<script>
	const cell = (...items) => items;
	let items = $state([{ sel: cell("a"), o: ["a", "b"] }, { sel: cell("b"), o: ["b", "c"] }]);

	export const read = () => [...items.map((x) => x.sel)];
	export const actions = [
		() => { items[0].o.unshift("z", "c") },
		() => { items.unshift({ sel: cell("c"), o: ["c"] }) },
		() => { items[1].o.shift() }
	];
</script>

{#each items as x}{#each x.o as v}<input type="checkbox" bind:group={x.sel} value={v} />{/each}{/each}
