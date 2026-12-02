<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
	let object = { value: 'foo' };
	let primitive = 'foo';
</script>

<p>{object.value}</p>
<Child bind:object />
<p>{primitive}</p>
<Child bind:primitive />
