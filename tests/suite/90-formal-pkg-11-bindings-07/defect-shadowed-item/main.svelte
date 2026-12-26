<script>
	const cell = (...items) => items;
	let g = $state({ sel: cell() });

	export const read = () => [g.sel];
	export const actions = [

	];
</script>

{#each ["a", "b"] as x}{#if true}{@const v = x}{#if true}{@const x = g}<input type="checkbox" bind:group={x.sel} value={v} />{/if}{/if}{/each}
