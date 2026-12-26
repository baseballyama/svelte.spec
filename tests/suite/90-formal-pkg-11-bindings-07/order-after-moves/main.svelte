<script>
	const cell = (...items) => items;
	let sel = $state(cell("1", "2", "3", "4"));
	let list = $state(["1", "2", "3", "4"]);
	let last = $state(false);

	export const read = () => [sel];
	export const actions = [
		() => { list.reverse() },
		() => { last = true },
		() => { list.reverse(); list.splice(2, 0, "5") },
		() => { list.push(list.shift()) },
		() => { list.unshift("6") }
	];
</script>

{#each list as v (v)}<input type="checkbox" bind:group={sel} value={v} />{/each}
{#if last}<input type="checkbox" bind:group={sel} value={"z"} />{/if}
