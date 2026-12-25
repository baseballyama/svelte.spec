<script>
	import Child from './Child.svelte';
	let x = $state(1), v = $state(1), w = $state(2);
	let list = $state([{ a: 1, b: [1, 2, 3] }]);
	let p = Promise.resolve(1);
</script>

{#await (x = 2, p)}<Child bind:x />{:then x}<button onclick={() => (x.a = 1)}>a</button><Child bind:x={x.b} />{:catch e}<button onclick={() => (x = 1)}>b</button>{e}{/await}
{#await p}a{:then r}{r}{:catch x}{x}{/await}
<Child bind:x />
