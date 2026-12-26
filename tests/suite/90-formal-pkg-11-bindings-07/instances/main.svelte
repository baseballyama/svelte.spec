<script>
	import Child from './Child.svelte';
	const cell = (...items) => items;
	let picked = $state(cell("a"));
	let list = $state(["p"]);

	export const read = () => [picked];
	export const actions = [
		() => { list.unshift("q") },
		() => { list.length = 0 }
	];
</script>

<input type="checkbox" bind:group={picked} value={"a"} />
<input type="checkbox" bind:group={picked} value={"z"} />
<Child bind:group={picked} first={"a"} second={"b"} />
<Child bind:group={picked} first={"a"} second={"c"} />
{#each list as v}<Child bind:group={picked} first={v} second={"d"} />{/each}
