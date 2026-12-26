<script>
	import Child from './Child.svelte';
	let more = {};
</script>

<Child a={1} {...more} />
<button on:click={() => (more = { b: 2, c: 3 })}>pass</button>
