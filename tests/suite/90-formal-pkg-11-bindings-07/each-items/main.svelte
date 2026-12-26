<script>
	const cell = (...items) => items;
	let items = $state([{ sel: cell("b"), o: { sel: cell() } }, { sel: cell(), o: { sel: cell() } }]);
	let a = $state([cell(), cell()]);

	export const read = () => [...items.map((x) => x.sel), ...items.map((x) => x.o.sel), ...a];
	export const actions = [
		() => { a.push(cell("d")); items.push({ sel: cell("a", "f"), o: { sel: cell("a") } }) },
		() => { items.pop() }
	];
</script>

{#each items as x}{#each ["a", "b", "c"] as v}<input type="checkbox" bind:group={x.sel} value={v} />{/each}{/each}
{#each items as _, i}{#each ["d", "e"] as v}<input type="checkbox" bind:group={a[i]} value={v} />{/each}{/each}
{#each items as { o }}{#each ["f", "a"] as v}<input type="checkbox" bind:group={o.sel} value={v} />{/each}{/each}
