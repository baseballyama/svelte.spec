<script>
	const cell = (...items) => items;
	let items = $state([{ sel: cell("b") }, { sel: cell() }]);
	let g = $state({ sel: cell() });

	export const read = () => [...items.map((x) => x.sel), g.sel];
	export const actions = [
		() => { items.push({ sel: cell("a") }) }
	];
</script>

{#each items as x}{@const s = x}<input type="checkbox" bind:group={s.sel} value={"a"} />
<input type="checkbox" bind:group={s.sel} value={"b"} />{/each}
{#each ["c", "d"] as v}{#if true}{@const h = g}<input type="checkbox" bind:group={h.sel} value={v} />{/if}{/each}
