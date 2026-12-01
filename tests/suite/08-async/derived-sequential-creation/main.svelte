<script>
	import Child from './Child.svelte';

	let x = $state(1);
	let y = $state(1);

	const resolvers = [];

	function load(name, value) {
		console.log(`start ${name} ${value}`);
		return new Promise((resolve) => resolvers.push(() => resolve(value)));
	}
</script>

<button onclick={() => resolvers.shift()?.()}>shift</button>
<button onclick={() => { x++; y++; }}>both</button>

<svelte:boundary>
	<Child {x} {y} {load} />

	{#snippet pending()}
		<p>loading</p>
	{/snippet}
</svelte:boundary>
