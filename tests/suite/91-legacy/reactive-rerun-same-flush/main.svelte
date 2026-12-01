<script>
	import Child from './Child.svelte';
	let x = 0;
	let v = 0;
	$: console.log('parent', x, v);
</script>

<Child bind:v {x} />
<button on:click={() => x++}>x</button>
