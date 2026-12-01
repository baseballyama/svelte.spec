<script>
	import Child from './Child.svelte';
	let child;
</script>

<Child bind:this={child} version={2} />
<button on:click={() => console.log(child.version, child.greet('x'), typeof child.K, child.alias)}>x</button>
