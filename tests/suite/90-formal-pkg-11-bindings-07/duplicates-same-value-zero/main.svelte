<script>
	const cell = (...items) => items;
	let sel = $state(cell());

	export const read = () => [sel];
	export const actions = [

	];
</script>

<input type="checkbox" bind:group={sel} value={NaN} />
<input type="checkbox" bind:group={sel} value={0} />
<input type="checkbox" bind:group={sel} value={NaN} />
<input type="checkbox" bind:group={sel} value={-0} />
<input type="checkbox" bind:group={sel} value={null} />
<input type="checkbox" bind:group={sel} value={undefined} />
<input type="checkbox" bind:group={sel} value={false} />
<input type="checkbox" bind:group={sel} value={""} />
