<script>
	const cell = (...items) => items;
	let items = $state([{ id: 1, sel: cell("b") }, { id: 2, sel: cell() }]);
	let a = $state([cell(), cell()]);

	export const read = () => [...items.map((x) => x.sel), ...a];
	export const actions = [
		() => { items.reverse() },
		() => { items.reverse(); items.push({ id: 3, sel: cell() }); a.push(cell("c")) },
		() => { items.pop(); a.pop() }
	];
</script>

{#each items as x (x.id)}{#each ["a", "b"] as v}<input type="checkbox" bind:group={x.sel} value={v} />{/each}{/each}
{#each a as _, i (i)}{#each ["c", "d"] as v}<input type="checkbox" bind:group={a[i]} value={v} />{/each}{/each}
