<script>
	const cell = (...items) => items;
	let gs = $state([{ parts: [], sel: cell() }, { parts: [], sel: cell() }]);

	export const read = () => [...gs.map((g) => g.sel)];
	export const actions = [

	];
</script>

{#each gs as x}{#each x.parts as x}{:else}<input type="checkbox" bind:group={x.sel} value={"a"} />
<input type="checkbox" bind:group={x.sel} value={"b"} />{/each}{/each}
