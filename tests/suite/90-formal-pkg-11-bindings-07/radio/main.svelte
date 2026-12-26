<script>
	const cell = (...items) => items;
	let sel = $state(cell());
	let show = $state(true);

	export const read = () => [sel];
	export const actions = [
		() => { show = false },
		() => { show = true }
	];
</script>

<input type="radio" bind:group={sel} value={"a"} />
{#if show}<input type="radio" bind:group={sel} value={"b"} />{/if}
{#each ["b", "c"] as v}<input type="radio" bind:group={sel} value={v} />{/each}
