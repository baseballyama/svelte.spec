<script>
	const cell = (...items) => items;
	let items = $state([{ sel: cell() }, { sel: cell() }]);
	let g = $state({ sel: cell() });

	export const read = () => [...items.map((x) => x.sel), g.sel];
	export const actions = [

	];
</script>

{#each items as x}{#snippet s(v)}<input type="checkbox" bind:group={x.sel} value={v} />{/snippet}{@render s("a")}{@render s("b")}{/each}
{#each ["c", "d"] as v}{#snippet t(p)}<input type="checkbox" bind:group={g[p]} value={v} />{/snippet}{@render t("sel")}{/each}
