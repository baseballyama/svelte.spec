<script>
	const cell = (...items) => items;
	let items = $state([{ sel: cell(), sub: [{ sel: cell() }] }, { sel: cell(), sub: [{ sel: cell() }] }]);

	export const read = () => [...items.map((x) => x.sel), ...items.map((x) => x.sub[0].sel)];
	export const actions = [

	];
</script>

{#each items as x}<input type="checkbox" bind:group={x.sel} value={"a"} />
<input type="checkbox" bind:group={x.sel} value={"b"} />
{#each x.sub as x}<input type="checkbox" bind:group={x.sel} value={"c"} />
<input type="checkbox" bind:group={x.sel} value={"d"} />{/each}{/each}
{#each items as x}<input type="checkbox" bind:group={x.sel} value={"a"} />
<input type="checkbox" bind:group={x.sel} value={"e"} />{/each}
