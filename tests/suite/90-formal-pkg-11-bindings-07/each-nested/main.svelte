<script>
	const cell = (...items) => items;
	let gs = $state([{ sel: cell(), parts: [{ sel: cell() }, { sel: cell() }] }, { sel: cell(), parts: [{ sel: cell() }, { sel: cell() }] }]);

	export const read = () => [...gs.map((g) => g.sel), ...gs.flatMap((g) => g.parts.map((p) => p.sel))];
	export const actions = [
		() => { gs[0].parts.push({ sel: cell("b") }) }
	];
</script>

{#each gs as g}{#each g.parts as p}<input type="checkbox" bind:group={p.sel} value={"a"} />
<input type="checkbox" bind:group={p.sel} value={"b"} />{/each}{/each}
{#each ["r", "s"] as row}{#each gs as g}<input type="checkbox" bind:group={g.sel} value={row} />{/each}{/each}
