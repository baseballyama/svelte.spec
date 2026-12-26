<script>
	const cell = (...items) => items;
	let a = $state({ x: { y: cell() }, 'x"].["y': cell() });

	export const read = () => [a.x.y, a['x"].["y']];
	export const actions = [

	];
</script>

<input type="checkbox" bind:group={a["x"]["y"]} value={"a"} />
<input type="checkbox" bind:group={a['x"].["y']} value={"b"} />
