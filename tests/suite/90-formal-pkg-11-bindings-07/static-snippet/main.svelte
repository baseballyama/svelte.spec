<script>
	const cell = (...items) => items;
	let a = $state({ x: cell(), y: cell() });

	export const read = () => [a.x, a.y];
	export const actions = [

	];
</script>

{#snippet s(k)}<input type="checkbox" bind:group={a[k]} value={"1"} />
<input type="checkbox" bind:group={a[k]} value={"2"} />
<input type="checkbox" bind:group={a.x} value={k} />{/snippet}{@render s("x")}{@render s("y")}
