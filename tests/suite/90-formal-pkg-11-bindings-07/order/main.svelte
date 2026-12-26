<script>
	const cell = (...items) => items;
	let sel = $state(cell("5"));
	let list = $state(["3", "5"]);
	let first = $state(false);
	let middle = $state(false);
	let last = $state(false);

	export const read = () => [sel];
	export const actions = [
		() => { first = true },
		() => { list.splice(1, 0, "4") },
		() => { middle = last = true },
		() => { first = false },
		() => { list.unshift("0"); first = true },
		() => { list.splice(1, 2); middle = false },
		() => { list.splice(1, 0, "x", "y"); middle = true }
	];
</script>

{#if first}<input type="checkbox" bind:group={sel} value={"1"} />
<input type="checkbox" bind:group={sel} value={"2"} />{/if}
{#each list as v (v)}<input type="checkbox" bind:group={sel} value={v} />{/each}
{#if middle}<input type="checkbox" bind:group={sel} value={"6"} />{/if}
<input type="checkbox" bind:group={sel} value={"7"} />
{#if last}<input type="checkbox" bind:group={sel} value={"8"} />{/if}
