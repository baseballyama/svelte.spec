<script>
	import Child from './Child.svelte';
	let child;
</script>

<Child bind:this={child} k="x" f="y" renamed="z" />
<button on:click={() => console.log(child.k, child.f(), child.renamed)}>x</button>
