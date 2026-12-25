<script>
	import Child from './Child.svelte';
	let a = $state();
	let b = $state();
</script>

<Child this="a" this="b" />
<Child this="a" bind:this={a} />
<Child bind:this={a} bind:this={b} />
