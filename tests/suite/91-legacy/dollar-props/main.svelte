<script>
	import Child from './Child.svelte';
	let b = 2;
</script>

<Child a={1} {b} c="3" />
<button on:click={() => b++}>x</button>
