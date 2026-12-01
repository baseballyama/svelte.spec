<script>
	import Child from './Child.svelte';
	let a = 1;
	let b = 1;
</script>

<Child v={a + b} />
<button on:click={() => { a = 0; b = 2; }}>x</button>
