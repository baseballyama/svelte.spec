<script>
	const cell = (...items) => items;
	let items = $state([{ id: 1, sel: cell() }, { id: 2, sel: cell() }]);

	export const read = () => [...items.map((x) => x.sel)];
	export const actions = [
		() => { items.unshift({ id: 3, sel: cell() }) },
		() => { items.splice(0, 1); items.push({ id: 4, sel: cell() }) }
	];
</script>

{#each items as x (x.id)}{#each ["a", "b"] as v}<input type="checkbox" bind:group={x.sel} value={v} />{/each}{/each}
