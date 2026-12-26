<script>
	import Child from './Child.svelte';
	let child;
	let x = { n: 1 };
</script>

<Child bind:this={child} p={x} />
<button on:click={() => child.mutate()}>mutate</button>
