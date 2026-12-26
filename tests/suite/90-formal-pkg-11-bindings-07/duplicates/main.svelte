<script>
	const o = { id: 1 }; const p = { id: 2 };
	const cell = (...items) => items;
	let sel = $state(cell());
	let show = $state(true);

	export const read = () => [sel];
	export const actions = [
		() => { show = false }
	];
</script>

<input type="checkbox" bind:group={sel} value={"a"} />
<input type="checkbox" bind:group={sel} value={1} />
<input type="checkbox" bind:group={sel} value={o} />
<input type="checkbox" bind:group={sel} value={"b"} />
<input type="checkbox" bind:group={sel} value={"a"} />
<input type="checkbox" bind:group={sel} value={"1"} />
<input type="checkbox" bind:group={sel} value={p} />
{#if show}<input type="checkbox" bind:group={sel} value={o} />
<input type="checkbox" bind:group={sel} value={"b"} />
<input type="checkbox" bind:group={sel} value={1} />{/if}
<input type="checkbox" bind:group={sel} />
<input type="checkbox" bind:group={sel} />
