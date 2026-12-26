<script>
	const cell = (...items) => items;
	let sel = $state(cell("a", "b", "c", "d"));
	let show = $state(true);
	let list = $state(["c", "d", "e"]);

	export const read = () => [sel];
	export const actions = [
		() => { show = false },
		() => { list.splice(1, 2) },
		() => { list.length = 0 }
	];
</script>

{#if show}<input type="checkbox" bind:group={sel} value={"a"} />{/if}
<input type="checkbox" bind:group={sel} value={"b"} />
{#each list as v}<input type="checkbox" bind:group={sel} value={v} />{/each}
