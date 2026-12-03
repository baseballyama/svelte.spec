<script>
	import Child from './Child.svelte';
	let obj = { x: 0 };
</script>

<button id="mutate" on:click={() => (obj.x += 1)}>mutate</button>
<button id="replace" on:click={() => (obj = { ...obj, x: obj.x + 1 })}>replace</button>
<p>{obj.x}</p>
<Child {obj} />
