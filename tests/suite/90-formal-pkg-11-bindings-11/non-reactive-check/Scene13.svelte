<script>
	import Child from './Child.svelte';
	const o = { a: 'x', b: 'y' };
</script>

<Child bind:this={o.a} />
