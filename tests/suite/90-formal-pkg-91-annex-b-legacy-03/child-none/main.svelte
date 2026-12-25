<svelte:options immutable={false} />

<script>
	import Child from './Child.svelte';
	let obj = { x: 0 };
</script>

<button id="mutate" onclick={() => (obj.x += 1)}>mutate</button>
<button id="replace" onclick={() => (obj = { x: obj.x + 1 })}>replace</button>
<p>{obj.x}</p>
<Child {obj} />
