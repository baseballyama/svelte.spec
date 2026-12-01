<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';

	let obj = { n: 0 };
</script>

<Child bind:value={obj} />
<p>{obj.n}</p>
